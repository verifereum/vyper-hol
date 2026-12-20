(*
 * The Venom-to-assembly half of codegen_correct, with resource bounds,
 * for the sufficient-gas theorem S7g: a context run that terminates
 * within fuel, with memory accesses below M, is simulated by an
 * assembly run of bounded length whose steps touch memory only below a bound.
 *
 * TOP-LEVEL:
 *   codegen_entry_asm_bounded - asm_run_bounded from entry_asm_state
 *)

Theory codegenEntryBounded
Ancestors
  codegenEntryFacts codegenEntrySymbolicOwn codegenLabelDisciplined
  fnPlanPlaceRevertPostamble
  codegenEntrySim asmRunBounded codegenEntryRel contextCodegenRel unitMemInv
  codegen asmSem venomExecSemantics venomState unitShapeDefs o2UnitShapeDefs codeJumpMap fnPlanPlaceDfsBlock
  passSimulationDefs frameRel venomInst codegenRel venomRunBounded
  contextCodegenRelProps venomToAsmProps fnSimSpec
  venomRetProps fcgDefs stackPlanGen

val _ = Parse.hide "cp";

(* The resource simulation carries its static step bound and creation
   safety on the same execution witness. Administrative fragments cannot
   create; marked CREATE/CREATE2 simulations obtain their size bound from
   Inv. Every assembly memory range is bounded by twice the word range,
   so creation safety and terminal execution give asm_run_bounded.
   The function budget already includes the generated entry prefix. *)
Theorem codegen_entry_asm_bounded_state_reloc_at:
  !sh rpolicy unit cp prog fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit
    ==>
    ?N H. !lo o2pc Inv vs as.
      code_jump_map_ok prog lo o2pc /\
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      codegen_asm_entry_rel_reloc lo cp prog vs as /\
      terminates (run_context fuel unit.cu_context vs) /\
      (!fn inst s. Inv unit.cu_context fn inst s /\ ~in_revert_forward fn s ==>
         EVERY (\(off,len). len = 0 \/ off + len <= M) (inst_mem_ranges inst s)) /\
      (!fn inst s. Inv unit.cu_context fn inst s ==> inst_create_size_ok inst s)
      ==>
      asm_run_bounded lo o2pc
        prog H N as
Proof
  rpt gen_tac >> strip_tac >>
  qexistsl_tac [`SUC (fn_sim_budget unit.cu_context prog fuel)`,
                `2 * dimword (:256)`] >>
  rpt gen_tac >> strip_tac >>
  drule_all codegen_entry_selection_at >> strip_tac >>
  `lookup_function fe.fn_name unit.cu_context.ctx_functions = SOME fe`
    by simp[lookup_function_def, listTheory.FIND_thm] >>
  `EVERY (\inst. ~MEM inst.inst_opcode [RET; RETFMP; DRET]) (fn_insts fe)`
    by metis_tac[codegen_entry_no_returns] >>
  `!ret vs'. run_context fuel unit.cu_context vs <> IntRet ret vs'`
    by (rpt gen_tac >> irule run_context_not_int_ret >>
        rpt strip_tac >> gvs[]) >>
  `run_context fuel unit.cu_context vs = run_blocks fuel unit.cu_context fe
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)`
    by simp[run_context_def, run_function_def, lookup_function_def,
            listTheory.FIND_thm] >>
  `?r rs. cp.cp_regions = r :: rs`
    by (drule generate_context_plan_regions_length >>
        Cases_on `cp.cp_regions` >> gvs[]) >>
  `asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp r.sr_plan)`
    by (fs[codegen_asm_entry_rel_reloc_def] >>
        metis_tac[codegen_assembly_first_region]) >>
  `fn_entry_state_rel cp fe
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
    as 0w []`
    by (fs[codegen_asm_entry_rel_reloc_def] >>
        metis_tac[codegen_entry_fn_state_rel_fields]) >>
  `MEM fe.fn_name (fcg_analyze unit.cu_context).fcg_reachable`
    by (irule codegen_entry_reachable >>
        gvs[codegen_context_obligations_def]) >>
  mp_tac codegen_invoke_targets_retpc_at >> (impl_tac >- simp[]) >> strip_tac >>
  mp_tac (CONJUNCT1 (Q.SPECL [`sh`, `T`, `fuel`] gen_fn_sims_resource_all_reloc)) >>
  rewrite_tac[gen_fn_sim_at_reloc_def] >>
  disch_then (qspecl_then [`rpolicy`, `unit`, `cp`, `prog`, `unit.cu_context`,
    `lo`, `o2pc`,
    `0`, `r`, `fe`,
    `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`,
    `as`, `Inv`, `0w`, `0`, `[]`] mp_tac) >>
  impl_tac
  >- (gvs[codegen_asm_entry_rel_reloc_def, fn_has_retpc_def] >> metis_tac[]) >>
  simp[cost_le_def] >> strip_tac >> suspend "bounded"
QED

Resume codegen_entry_asm_bounded_state_reloc_at[bounded]:
  `!n R. n <= fn_sim_budget unit.cu_context prog fuel /\
    create_safe_prefix lo o2pc prog n as /\
    asm_steps lo o2pc prog n as = R /\
    (?t. R = AsmHalt t \/ R = AsmRevert t \/ R = AsmFault t) ==>
    asm_run_bounded lo o2pc
      prog (2 * dimword (:256)) (SUC (fn_sim_budget unit.cu_context prog fuel)) as`
    by (rpt strip_tac >> irule asm_run_bounded_mono >>
        qexists_tac `SUC n` >> simp[] >>
        irule create_safe_prefix_run_bounded >>
        goal_assum (drule_at Any) >> simp[]) >>
  Cases_on `run_context fuel unit.cu_context vs` >>
  gvs[terminates_def] >> metis_tac[run_context_not_ok]
QED

Finalise codegen_entry_asm_bounded_state_reloc_at

Theorem codegen_entry_asm_bounded_state_reloc:
  !rpolicy unit cp prog fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit
    ==>
    ?N H. !lo Inv vs as.
      code_labels_agree prog lo /\
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      codegen_asm_entry_rel_reloc lo cp prog vs as /\
      terminates (run_context fuel unit.cu_context vs) /\
      (!fn inst s. Inv unit.cu_context fn inst s /\ ~in_revert_forward fn s ==>
         EVERY (\(off,len). len = 0 \/ off + len <= M) (inst_mem_ranges inst s)) /\
      (!fn inst s. Inv unit.cu_context fn inst s ==> inst_create_size_ok inst s)
      ==>
      asm_run_bounded lo (build_offset_to_pc prog)
        prog H N as
Proof
  rpt gen_tac >> strip_tac >>
  drule_all (REWRITE_RULE [unit_shape_ok_at_o1]
    (Q.SPEC `ShapeO1` codegen_entry_asm_bounded_state_reloc_at)) >>
  disch_then (qspecl_then [`fuel`, `M`] strip_assume_tac) >>
  qexistsl_tac [`N`, `H`] >> rpt gen_tac >> strip_tac >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)` by
    metis_tac[code_labels_agree_jump_map_ok, codegen_assembly_symbols_ok] >>
  first_x_assum (qspecl_then [`lo`, `build_offset_to_pc prog`,
    `Inv`, `vs`, `as`] mp_tac) >> gvs[arithmeticTheory.ADD_COMM] >> metis_tac[]
QED


Theorem codegen_entry_asm_bounded_state:
  !rpolicy unit cp prog fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit
    ==>
    ?N H. !Inv vs as.
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      codegen_asm_entry_rel cp prog vs as /\
      terminates (run_context fuel unit.cu_context vs) /\
      (!fn inst s. Inv unit.cu_context fn inst s /\ ~in_revert_forward fn s ==>
         EVERY (\(off,len). len = 0 \/ off + len <= M) (inst_mem_ranges inst s)) /\
      (!fn inst s. Inv unit.cu_context fn inst s ==> inst_create_size_ok inst s)
      ==>
      asm_run_bounded (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
        prog H N as
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_entry_asm_bounded_state_reloc >>
  disch_then (qspecl_then [`fuel`, `M`] strip_assume_tac) >>
  qexistsl_tac [`N`, `H`] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`SND (compute_label_offsets prog)`,
    `Inv`, `vs`, `as`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC,
             simp[codegen_asm_entry_rel_reloc_def, GSYM codegen_asm_entry_rel_def]]) >>
  simp[]
QED

(* The bound from the codegen frame's initial context. *)
Theorem codegen_entry_asm_bounded:
  !rpolicy unit cp prog fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit
    ==>
    ?N H. !Inv vs es.
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      initial_ctx_rel cp prog unit.cu_context vs es /\
      terminates (run_context fuel unit.cu_context vs) /\
      (!fn inst s. Inv unit.cu_context fn inst s /\ ~in_revert_forward fn s ==>
         EVERY (\(off,len). len = 0 \/ off + len <= M) (inst_mem_ranges inst s)) /\
      (!fn inst s. Inv unit.cu_context fn inst s ==> inst_create_size_ok inst s)
      ==>
      asm_run_bounded (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
        prog H N (entry_asm_state vs es)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_entry_asm_bounded_state >>
  disch_then (qspecl_then [`fuel`, `M`] strip_assume_tac) >>
  qexistsl_tac [`N`, `H`] >> rpt strip_tac >>
  drule initial_ctx_codegen_asm_entry_rel >> strip_tac >>
  first_x_assum irule >> qexistsl_tac [`Inv`, `vs`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Two memory invariants of a run hold together, with the conjunction of
   their reachability witnesses. *)
Theorem mem_inv_conj:
  mem_inv M1 ctx vs /\ mem_inv M2 ctx vs ==>
  mem_inv (\c f i s. M1 c f i s /\ M2 c f i s) ctx vs
Proof
  simp[mem_inv_def] >>
  disch_then (CONJUNCTS_THEN2 (qx_choose_then `I1` strip_assume_tac)
                               (qx_choose_then `I2` strip_assume_tac)) >>
  qexists_tac `\c f i s. I1 c f i s /\ I2 c f i s` >>
  simp[codegen_reachability_package_conj]
QED

(* The bound from the Venom run's resource bound: venom_run_bounded's
   memory invariant has its own reachability witness, and the conjunction
   of it with Inv carries both the obligations and the memory bound. *)
Theorem codegen_entry_asm_bounded_run_reloc_at:
  !sh rpolicy unit cp prog fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit
    ==>
    ?N H. !lo o2pc Inv vs as.
      code_jump_map_ok prog lo o2pc /\
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      codegen_asm_entry_rel_reloc lo cp prog vs as /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      asm_run_bounded lo o2pc
        prog H N as
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_entry_asm_bounded_state_reloc_at >>
  disch_then (qspecl_then [`fuel`, `M`] strip_assume_tac) >>
  qexistsl_tac [`N`, `H`] >> rpt gen_tac >> strip_tac >>
  fs[venom_run_bounded_def] >>
  qpat_x_assum `mem_inv (\ctx fn inst s. in_revert_forward fn s \/ _) _ _`
    (fn th1 =>
     qpat_x_assum `mem_inv (\ctx fn inst s. inst_create_size_ok inst s) _ _`
       (fn th2 => mp_tac (MATCH_MP mem_inv_conj (CONJ th1 th2)))) >>
  disch_then (qx_choose_then `MemInv` strip_assume_tac o
              REWRITE_RULE [mem_inv_def]) >>
  qpat_x_assum `!lo o2pc Inv vs as. _` (qspecl_then
    [`lo`, `o2pc`, `\c f i s. Inv c f i s /\ MemInv c f i s`, `vs`, `as`] mp_tac) >>
  simp[] >> disch_then irule >>
  gvs[codegen_context_obligations_conj, codegen_reachability_package_conj] >>
  metis_tac[]
QED

Theorem codegen_entry_asm_bounded_run_reloc:
  !rpolicy unit cp prog fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit
    ==>
    ?N H. !lo Inv vs as.
      code_labels_agree prog lo /\
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      codegen_asm_entry_rel_reloc lo cp prog vs as /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      asm_run_bounded lo (build_offset_to_pc prog)
        prog H N as
Proof
  rpt gen_tac >> strip_tac >>
  drule_all (REWRITE_RULE [unit_shape_ok_at_o1]
    (Q.SPEC `ShapeO1` codegen_entry_asm_bounded_run_reloc_at)) >>
  disch_then (qspecl_then [`fuel`, `M`] strip_assume_tac) >>
  qexistsl_tac [`N`, `H`] >> rpt gen_tac >> strip_tac >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)` by
    metis_tac[code_labels_agree_jump_map_ok, codegen_assembly_symbols_ok] >>
  first_x_assum (qspecl_then [`lo`, `build_offset_to_pc prog`,
    `Inv`, `vs`, `as`] mp_tac) >> simp[]
QED


Theorem codegen_entry_asm_bounded_run_at:
  !sh rpolicy unit cp prog fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit
    ==>
    ?N H. !Inv vs as.
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      codegen_asm_entry_rel cp prog vs as /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      asm_run_bounded (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
        prog H N as
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_entry_asm_bounded_run_reloc_at >>
  disch_then (qspecl_then [`fuel`, `M`] strip_assume_tac) >>
  qexistsl_tac [`N`, `H`] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`SND (compute_label_offsets prog)`,
    `build_offset_to_pc prog`, `Inv`, `vs`, `as`] mp_tac) >>
  `code_jump_map_ok prog (SND (compute_label_offsets prog)) (build_offset_to_pc prog)` by
    (irule code_jump_map_ok_at_assembly_offsets >> simp[] >>
     metis_tac[codegen_assembly_symbols_ok]) >>
  impl_tac
  >- (rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC,
             simp[codegen_asm_entry_rel_reloc_def, GSYM codegen_asm_entry_rel_def]]) >>
  simp[]
QED

Theorem codegen_entry_asm_bounded_run:
  !rpolicy unit cp prog fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit
    ==>
    ?N H. !Inv vs as.
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      codegen_asm_entry_rel cp prog vs as /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      asm_run_bounded (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
        prog H N as
Proof
  ACCEPT_TAC (REWRITE_RULE [unit_shape_ok_at_o1]
    (Q.SPEC `ShapeO1` codegen_entry_asm_bounded_run_at))
QED
