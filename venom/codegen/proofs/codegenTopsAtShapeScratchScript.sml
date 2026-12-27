(* Scratch: the code generator's tops at a general shape. *)
Theory codegenTopsAtShapeScratch
Ancestors
  codegenLabelDisciplined codegenEntrySim codegenEntryRel codeJumpMap
  fnSimSpec contextCodegenRel codegenRel unitShapeDefs o2UnitShapeDefs
  venomExecSemantics venomState asmSem symbolResolve codegen
  fnStaticAbortSpec contextStaticAbortRel codegenStaticAbort codegenAsmOpt
  codegenGasAsmOpt codegenStaticAbortAsmOpt staticAbortAsmOptCorrect
  codegenSymO2Rel codegenSymStaticAt o2DataLabelRefs venomCompilerWf
  asmSymTable asmSpliceOwn asmSymOwnCode asmSymBridge asmSymSem asmRunBounded
  venomExecProps venomRetProps venomInst fragExec asmTableDest
  asmOptFinalizerOwnO2 asmOptFinalizerOwn asmDataEnv asmRelocDataEnv
  asmWf asmFrameRel asmFrameRun asmOptimizer asmSymOwnStep
  codegenCorrectness codegenAsmStaticWf codegenSymRel codegenSymO2Mode
  fnPlanPlaceDfsBlock fnPlanPlaceRevertPostamble symFnSimSpec vfmDecreasesGas venomCompilerTypes list
  asmFrameSurplus asmOptFinalizerWithinOwn asmOptProtectedBound asmOwnProtectedReplay
  asmOwnProtectedWithin asmSymWithin codegenEntryBounded venomRunBounded
  passSimulationDefs frameGas frameStep words arithmetic

val _ = Parse.hide "cp";

(* What a unit whose data names a label assumes of the optimizer's run: the
   same result from s, and a bounded run from every start on the code.  The
   first O2 tops have no such unit. *)
Overload opt_result_transfer[local] = ``\unit prog prog' s.
    (unit_data_label_refs unit <> [] ==>
     !n. sym_terminal (asm_result_sym
           (asm_steps (lo_reloc prog prog') (build_offset_to_pc prog) prog n
              s)) ==>
         ?n'. sym_result_rel
           (asm_result_sym
             (asm_steps (lo_reloc prog prog') (build_offset_to_pc prog) prog n
                s))
           (asm_result_sym
             (asm_steps (SND (compute_label_offsets prog'))
                (build_offset_to_pc prog') prog' n' s)))``

Overload opt_bounded_transfer[local] = ``\unit prog prog'.
    (unit_data_label_refs unit <> [] ==>
     !N H. ?N' H'. !d s.
       s.as_pc = 0 /\ s.as_code = assemble prog' ++ d /\
       asm_run_bounded (lo_reloc prog prog') (build_offset_to_pc prog)
         prog H N s ==>
       asm_run_bounded (SND (compute_label_offsets prog'))
         (build_offset_to_pc prog') prog' H' N' s)``

Theorem codegen_entry_asm_sim_state_at:
  !sh lo o2pc fuel rpolicy unit cp prog Inv vs as.
    code_jump_map_ok prog lo o2pc /\
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    codegen_asm_entry_rel_reloc lo cp prog vs as
    ==>
    (!ret vs'. run_context fuel unit.cu_context vs <> IntRet ret vs') /\
    (!vs'. run_context fuel unit.cu_context vs = Halt vs' ==>
       ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
               venom_asm_terminal_rel vs' as') /\
    (!a vs'. run_context fuel unit.cu_context vs = Abort a vs' ==>
       ?n as'.
         ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
          (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
         venom_asm_terminal_rel vs' as')
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_entry_selection_at >> strip_tac >>
  `lookup_function fe.fn_name unit.cu_context.ctx_functions = SOME fe`
    by simp[lookup_function_def, listTheory.FIND_thm] >>
  `EVERY (\inst. ~MEM inst.inst_opcode [RET; RETFMP; DRET]) (fn_insts fe)`
    by metis_tac[codegen_entry_no_returns] >>
  conj_tac
  >- (rpt gen_tac >> irule run_context_not_int_ret >> rpt strip_tac >> gvs[]) >>
  `run_context fuel unit.cu_context vs = run_blocks fuel unit.cu_context fe
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)`
    by metis_tac[run_context_run_blocks] >>
  drule_all codegen_entry_blocks_sim_at >> disch_then (qspec_then `fuel` mp_tac) >> simp[]
QED

Definition gen_fn_sim_abort_at_reloc_def:
  gen_fn_sim_abort_at_reloc sh fuel <=>
    !rpolicy unit cp prog ctx lo o2pc i r fn vs as Inv ra pc_ret rest.
      ctx = unit.cu_context /\
      code_jump_map_ok prog lo o2pc /\
      generate_context_plan ctx = SOME cp /\
      codegen_assembly rpolicy unit = SOME prog /\
      unit_shape_ok_at sh unit /\
      i < LENGTH ctx.ctx_functions /\
      EL i ctx.ctx_functions = fn /\ EL i cp.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
      (!f inst callee_name args callee.
         MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
         MEM inst (fn_insts f) /\
         inst.inst_opcode = INVOKE /\
         inst.inst_operands = Label callee_name :: args /\
         lookup_function callee_name ctx.ctx_functions = SOME callee ==>
         fn_has_retpc callee) /\
      (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
      codegen_context_obligations_abort Inv ctx cp /\
      (!f inst l.
         MEM f ctx.ctx_functions /\ MEM inst (fn_insts f) /\
         inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
      reachability_closed Inv ctx /\ fn_entry_inv Inv ctx fn vs /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp r.sr_plan) /\
      LENGTH (get_params (HD fn.fn_blocks).bb_instructions) < dimword (:256) /\
      fn_entry_state_rel cp fn vs as ra rest /\
      (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret)
      ==>
      (!vs'. run_blocks fuel ctx fn vs = Halt vs' ==>
         ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
                 venom_asm_terminal_rel vs' as') /\
      (!a vs'. run_blocks fuel ctx fn vs = Abort a vs' ==>
         ?n as'. (asm_steps lo o2pc prog n as = AsmRevert as' \/
                  asm_steps lo o2pc prog n as = AsmFault as') /\
                 as'.as_requests = vs'.vs_requests) /\
      (!ret vs'. run_blocks fuel ctx fn vs = IntRet ret vs' ==>
         ?n as'. asm_steps lo o2pc prog n as = AsmOK as' /\
                 as'.as_pc = pc_ret /\
                 as'.as_stack = REVERSE ret.iret_values ++ rest /\
                 fn_return_state_rel ctx cp fn vs' as as')
End

Theorem gen_fn_sim_abort_at_reloc_specialize:
  !fuel. gen_fn_sim_abort_at_reloc ShapeO1 fuel ==> gen_fn_sim_abort_at fuel
Proof
  cheat
QED

Definition gen_fn_frame_sim_abort_at_reloc_def:
  gen_fn_frame_sim_abort_at_reloc sh fuel <=>
    !rpolicy unit cp prog ctx lo o2pc i fn r liveness dfg cfg ch growth
     spill_base lbl_ctr fn_ops ps_end bb pred ps ps_dfs block_ops ps_dfs_after
     vs as Inv ra pc_ret rest mem0.
      ctx = unit.cu_context /\
      code_jump_map_ok prog lo o2pc /\
      generate_context_plan ctx = SOME cp /\
      codegen_assembly rpolicy unit = SOME prog /\
      unit_shape_ok_at sh unit /\
      i < LENGTH ctx.ctx_functions /\
      EL i ctx.ctx_functions = fn /\ EL i cp.cp_regions = r /\
      MEM fn.fn_name (fcg_analyze ctx).fcg_reachable /\
      (!f inst callee_name args callee.
         MEM f ctx.ctx_functions /\ MEM f.fn_name (fcg_analyze ctx).fcg_reachable /\
         MEM inst (fn_insts f) /\
         inst.inst_opcode = INVOKE /\
         inst.inst_operands = Label callee_name :: args /\
         lookup_function callee_name ctx.ctx_functions = SOME callee ==>
         fn_has_retpc callee) /\
      (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
      codegen_context_obligations_abort Inv ctx cp /\
      (!f inst l.
         MEM f ctx.ctx_functions /\ MEM inst (fn_insts f) /\
         inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
      reachability_closed Inv ctx /\ fn_entry_inv Inv ctx fn vs /\
      liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
      cfg = cfg_analyze fn /\
      ch = cleanup_caller_height (LENGTH ctx.ctx_functions) ctx
             (fcg_analyze ctx) fn.fn_name /\
      growth = cleanup_growth_table ctx (fcg_analyze ctx) /\
      spill_base = r.sr_spill_base /\
      generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
        spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
      fn_ops = r.sr_plan /\
      ps_end.ps_alloc.sa_next_offset <= r.sr_spill_end /\
      lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb /\
      bb <> HD fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
      lineage_entry liveness dfg cfg fn
        (init_cleanup_plan_state ch growth spill_base lbl_ctr)
        pred bb.bb_label ps /\
      vs.vs_prev_bb = SOME pred /\
      dfs_block_state liveness dfg cfg fn
        (init_cleanup_plan_state ch growth spill_base lbl_ctr)
        vs.vs_current_bb ps_dfs /\
      generate_block_plan liveness dfg cfg fn bb ps_dfs =
        SOME (block_ops, ps_dfs_after) /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp block_ops) /\
      fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
      (!at. MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled ==>
         operand_val (frame_view fn ra vs) lo at =
         operand_val (frame_view fn ra vs) lo (normalize_operand dfg [] at)) /\
      (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret)
      ==>
      (!vs'. run_blocks fuel ctx fn vs = Halt vs' ==>
         ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\
                 venom_asm_terminal_rel vs' as') /\
      (!a vs'. run_blocks fuel ctx fn vs = Abort a vs' ==>
         ?n as'. (asm_steps lo o2pc prog n as = AsmRevert as' \/
                  asm_steps lo o2pc prog n as = AsmFault as') /\
                 as'.as_requests = vs'.vs_requests) /\
      (!ret vs'. run_blocks fuel ctx fn vs = IntRet ret vs' ==>
         ?n as'. asm_steps lo o2pc prog n as = AsmOK as' /\
                 as'.as_pc = pc_ret /\
                 as'.as_stack = REVERSE ret.iret_values ++ rest /\
                 context_memory_rel cp vs'.vs_memory as'.as_memory /\
                 (!b. context_spill_byte cp b /\
                      ~closure_spill_byte ctx cp fn.fn_name b ==>
                      read_byte b as'.as_memory = read_byte b mem0) /\
                 shared_state_rel vs' as')
End

Theorem gen_fn_frame_sim_abort_at_reloc_specialize:
  !fuel. gen_fn_frame_sim_abort_at_reloc ShapeO1 fuel ==> gen_fn_frame_sim_abort_at fuel
Proof
  cheat
QED

(* With no jump-table entry in the program, the steps that read jump tables
   are the plain own-code steps. *)
Theorem sym_own_tbl_no_data_label:
  !p. (!l. ~MEM (AsmDataLabel l) p) ==>
      sym_step_own_tbl p = sym_step_own p /\
      sym_run_own_tbl p = sym_run_own p /\
      sym_steps_own_tbl p = sym_steps_own p
Proof
  rpt strip_tac >>
  `!env w. sym_table_dest p env w = NONE` by
    (rpt gen_tac >> Cases_on `sym_table_dest p env w` >> simp[] >>
     drule table_dest_member >> simp[GSYM PULL_EXISTS] >>
     metis_tac[data_label_slots_mem_label, listTheory.MEM_FILTER]) >>
  `sym_step_own_tbl p = sym_step_own p` by
    (simp[FUN_EQ_THM] >> qx_genl_tac [`env`, `own`, `inst`, `ss`] >>
     Cases_on `inst = AsmOp "JUMP"` >> gvs[sym_step_own_tbl_def] >>
     simp[sym_step_own_def, sym_step_op_own_def, sym_step_op_def] >>
     Cases_on `ss.sym_stack` >> simp[sym_jump_tbl_def] >>
     rename1 `ss.sym_stack = dest :: rest` >> Cases_on `dest` >>
     simp[sym_jump_tbl_def, sym_jump_def, sym_jump_dest_def]) >>
  simp[FUN_EQ_THM] >> qx_genl_tac [`env`, `own`] >>
  (Induct >> ONCE_REWRITE_TAC [sym_run_own_tbl_def, sym_run_own_def] >>
   simp[sym_steps_own_tbl_def, sym_steps_own_def] >>
   qx_gen_tac `ss` >> Cases_on `ss.sym_base.as_pc >= LENGTH p` >>
   simp[] >> CASE_TAC >> simp[])
QED

Triviality asm_static_wf_tbl_frame_prog_ok:
  asm_static_wf_tbl p ==> asm_frame_prog_ok p
Proof
  rw[asm_static_wf_tbl_def, asm_frame_prog_ok_def] >> CCONTR_TAC >> gvs[] >>
  `j < LENGTH p` by decide_tac >>
  qpat_x_assum `!i. i < LENGTH p /\ is_data_inst _ ==> _`
    (qspec_then `j` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `EL k p = AsmDataHeader l` >>
  qpat_x_assum `asm_data_at_end p` mp_tac >>
  simp[asm_data_at_end_def] >>
  qexists_tac `k` >> fs[] >> qexists_tac `i` >> fs[]
QED

Triviality codegen_empty_refs_own_transfer:
  generate_context_plan unit.cu_context = SOME cp /\
  codegen_assembly rpolicy unit = SOME p /\ asm_opt_finalizer rpolicy p = SOME q /\
  unit_shape_ok_at ShapeO2 unit /\ codegen_context_obligations Inv unit.cu_context cp /\
  codegen_reachability_package Inv unit.cu_context vs /\
  label_flow_own_ok_at ShapeO2 unit.cu_context /\
  code_end_offset_ok_at ShapeO2 Inv unit.cu_context /\
  sym_unit_static_ok_at ShapeO2 unit /\ unit_data_refs_ok unit /\
  asm_static_wf_tbl p /\ unit_data_label_refs unit = [] /\
  code_jump_map_ok p (lo_reloc p q) (build_offset_to_pc p) /\
  codegen_asm_entry_rel_reloc (lo_reloc p q) cp p vs s /\
  s.as_pc = 0 /\ vs.vs_code = s.as_code /\
  ((?v. run_context fuel unit.cu_context vs = Halt v) \/
   (?a v. run_context fuel unit.cu_context vs = Abort a v)) ==>
  ((!n. sym_terminal (asm_result_sym (asm_steps (lo_reloc p q)
       (build_offset_to_pc p) p n s)) ==>
    ?m. sym_result_rel (asm_result_sym (asm_steps (lo_reloc p q)
         (build_offset_to_pc p) p n s))
         (asm_result_sym (asm_steps (SND (compute_label_offsets q))
           (build_offset_to_pc q) q m s))) \/
   ?v m out. run_context fuel unit.cu_context vs = Abort Revert_abort v /\
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q m s =
       AsmRevert out /\ out.as_returndata = v.vs_returndata)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `env = asm_data_env q s.as_code` >>
  `sym_unit_static_ok unit` by
    (simp[sym_unit_static_ok_def, EVERY_MEM] >> conj_tac
     >- (rpt strip_tac >> rename1 `MEM item ds.ds_items` >>
         Cases_on `item` >> simp[] >>
         `!l. ~MEM l (unit_data_label_refs unit)` by (asm_rewrite_tac[] >> simp[]) >>
         pop_assum (mp_tac o REWRITE_RULE [MEM_unit_data_label_refs]) >> metis_tac[]) >>
     fs[sym_unit_static_ok_at_def]) >>
  `!l. ~MEM (AsmDataLabel l) p` by metis_tac[codegen_assembly_no_data_label] >>
  `asm_static_wf p` by simp[asm_static_wf_iff_tbl] >>
  drule_then assume_tac asm_opt_finalizer_refines_own >>
  `asm_static_wf q /\ FILTER is_data_inst q = FILTER is_data_inst p` by
    fs[asm_refines_own_def] >>
  drule_all lo_reloc_data_env >> strip_tac >>
  `sym_table_lo_ok (lo_reloc p q) p env` by
    (simp[sym_table_lo_ok_def, MEM_FILTER] >>
     metis_tac[data_label_slots_mem_label, MEM_FILTER]) >>
  drule_then strip_assume_tac sym_own_tbl_no_data_label >>
  mp_tac (Q.SPECL [`ShapeO2`, `build_offset_to_pc p`, `T`, `lo_reloc p q`,
    `s.as_code`, `fuel`, `rpolicy`, `unit`, `cp`, `p`, `Inv`, `vs`, `s`, `env`]
    codegen_label_disciplined_mode_at) >>
  impl_tac >- (fs[Abbr`env`, focus_s7_symbolic_context_own_at_def]) >>
  simp[] >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`a`, `v`] (CONJUNCTS_THEN assume_tac)))
  >- (disj1_tac >> rpt strip_tac >> irule asm_opt_transfer_own_terminal >>
      simp[lo_reloc_code_labels_agree] >> qexists_tac `env` >>
      fs[label_disciplined_own_tbl_def, label_disciplined_own_def,
         Abbr`env`, asm_data_env_ok_asm_data_env] >>
      qpat_assum `sym_run_own_tbl p = _` (fn th => REWRITE_TAC [GSYM th]) >>
      first_assum ACCEPT_TAC) >>
  disj2_tac >>
  `sym_decode_abort T (lo_reloc p q) (build_offset_to_pc p) p env s.as_code
     unit.cu_context s (sym_init s) a v` by
    (qpat_assum `sym_steps_own_tbl p = _` (fn th =>
       fs[sym_decode_abort_at_def, sym_decode_abort_def, sym_steps_mode_at_def,
          sym_steps_mode_def] >> REWRITE_TAC [GSYM th]) >> metis_tac[]) >>
  `env = asm_data_env q s.as_code` by simp[Abbr`env`] >>
  drule_all (SRULE [] (Q.INST [`allow_own` |-> `T`, `start` |-> `s`,
    `own` |-> `s.as_code`] asm_opt_transfer_decode_abort)) >>
  metis_tac[]
QED

Theorem codegen_correct_asm_opt_own_at:
  !sh fuel rpolicy unit cplan prog prog' Inv vs es.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok_at sh unit /\
    codegen_context_obligations Inv unit.cu_context cplan /\
    codegen_reachability_package Inv unit.cu_context vs /\
    label_flow_own_ok_at sh unit.cu_context /\ code_end_offset_ok_at sh Inv unit.cu_context /\
    sym_unit_static_ok_at sh unit /\
    (sh = ShapeO2 ==> unit_data_refs_ok unit) /\
    vs.vs_code = assemble prog' ++ vs.vs_data_section /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
      (entry_asm_state vs es) /\
    asm_frame_rel prog' vs.vs_data_section es (entry_asm_state vs es) es /\
    opt_result_transfer unit prog prog' (entry_asm_state vs es)
    ==>
    ?r es'. run_call es = SOME (r, es') /\
            (frame_resource_starved es r es' \/
             venom_frame_rel es r es' (run_context fuel unit.cu_context vs))
Proof
  Cases_on `sh` >> rpt gen_tac >> simp[] >> strip_tac
  >- (irule codegen_correct_asm_opt_own >> metis_tac[]) >>
  qabbrev_tac `s = entry_asm_state vs es` >>
  `s.as_pc = 0 /\ vs.vs_code = s.as_code` by simp[Abbr`s`, entry_asm_state_def] >>
  `code_jump_map_ok prog (lo_reloc prog prog') (build_offset_to_pc prog)` by
    metis_tac[codegen_assembly_symbols_ok, code_labels_agree_jump_map_ok,
      lo_reloc_code_labels_agree] >>
  `asm_static_wf_tbl prog` by
    metis_tac[codegen_asm_static_wf_tbl, codegen_context_obligations_def] >>
  `asm_frame_prog_ok prog'` by
    metis_tac[asm_static_wf_tbl_frame_prog_ok, REWRITE_RULE
      [finalizer_correct_own_tbl_def, asm_refines_own_tbl_def, CONJ_ASSOC]
      asm_opt_finalizer_correct_own_tbl] >>
  drule_all codegen_entry_asm_sim_state_at >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  Cases_on `run_call es` >- fs[run_call_eq_tr] >>
  rename1 `run_call es = SOME res` >> PairCases_on `res` >>
  qexistsl_tac [`res0`, `res1`] >> simp[] >>
  Cases_on `frame_resource_starved es res0 res1` >> simp[] >>
  qspecl_then [`n'`, `prog'`, `vs.vs_data_section`, `es`, `s`, `es`, `res0`, `res1`]
    (assume_tac o Q.GEN `n'`) asm_frame_run >>
  reverse (Cases_on `(?v. run_context fuel unit.cu_context vs = Halt v) \/
    (?a v. run_context fuel unit.cu_context vs = Abort a v)`)
  >- (Cases_on `run_context fuel unit.cu_context vs` >>
      gvs[venom_frame_rel_def, run_context_not_ok]) >>
  `(!n. sym_terminal (asm_result_sym (asm_steps (lo_reloc prog prog')
         (build_offset_to_pc prog) prog n s)) ==>
        ?m. sym_result_rel (asm_result_sym (asm_steps (lo_reloc prog prog')
          (build_offset_to_pc prog) prog n s)) (asm_result_sym
          (asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog') prog' m s))) \/
    ?v m out. run_context fuel unit.cu_context vs = Abort Revert_abort v /\
      asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog') prog' m s =
        AsmRevert out /\ out.as_returndata = v.vs_returndata` by
    (Cases_on `unit_data_label_refs unit = []`
     >- (match_mp_tac (Q.INST [`cp` |-> `cplan`, `Inv` |-> `Inv`,
           `rpolicy` |-> `rpolicy`] codegen_empty_refs_own_transfer) >> simp[]) >>
     fs[])
  >- (Cases_on `run_context fuel unit.cu_context vs` >>
      gvs[venom_frame_rel_def, run_context_not_ok] >>
      rpt (first_x_assum (drule_then strip_assume_tac)) >> gvs[] >>
      rename1 `asm_steps _ _ prog n s = _` >>
      qpat_x_assum `!k. sym_terminal _ ==> _` (qspec_then `n` mp_tac) >>
      simp[asm_result_sym_def, sym_terminal_def] >> disch_then (qx_choose_then `steps` assume_tac) >>
      Cases_on `asm_steps (SND (compute_label_offsets prog'))
        (build_offset_to_pc prog') prog' steps s` >>
      gvs[asm_result_sym_def, sym_result_rel_def] >>
      qpat_x_assum `!n'. _` (qspec_then `steps` mp_tac) >> simp[] >>
      strip_tac >> gvs[venom_asm_terminal_rel_def] >> metis_tac[sym_obs_sym_init_fields]) >>
  rename1 `asm_steps _ _ prog' m s = AsmRevert out` >>
  qpat_assum `!n'. _` (qspec_then `m` mp_tac) >>
  simp[venom_frame_rel_def] >> metis_tac[]
QED

(* codegen_correct_fin (e2eCorrectness) at either shape: codegen_correct_at for
   the identity finalizer, codegen_correct_asm_opt_own_at for the optimizer.
   A ShapeO2 unit whose data names no label meets opt_result_transfer, which
   the latter asks. *)
Theorem codegen_correct_fin_at:
  !sh fuel fin rpolicy unit cplan prog prog' Inv vs es.
    fin IN accepted_finalizers /\
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    fin rpolicy prog = SOME prog' /\
    unit_shape_ok_at sh unit /\
    codegen_context_obligations Inv unit.cu_context cplan /\
    codegen_reachability_package Inv unit.cu_context vs /\
    (fin = K SOME ==> initial_ctx_rel cplan prog unit.cu_context vs es) /\
    (fin = asm_opt_finalizer ==>
      label_flow_own_ok_at sh unit.cu_context /\
      code_end_offset_ok_at sh Inv unit.cu_context /\
      sym_unit_static_ok_at sh unit /\
      (sh = ShapeO2 ==>
         unit_data_refs_ok unit /\ unit_data_label_refs unit = []) /\
      vs.vs_code = assemble prog' ++ vs.vs_data_section /\
      codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
        (entry_asm_state vs es) /\
      asm_frame_rel prog' vs.vs_data_section es (entry_asm_state vs es) es)
    ==>
    ?r es'. run_call es = SOME (r, es') /\
            (frame_resource_starved es r es' \/
             venom_frame_rel es r es' (run_context fuel unit.cu_context vs))
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `fin = K SOME`
  >- (irule codegen_correct_at >> metis_tac[]) >>
  `fin = asm_opt_finalizer` by fs[accepted_finalizers_def] >>
  Cases_on `sh`
  >- (qspecl_then [`fuel`, `rpolicy`, `unit`, `cplan`, `prog`, `prog'`,
        `Inv`, `vs`, `es`] mp_tac codegen_correct_asm_opt_own >> fs[]) >>
  qspecl_then [`ShapeO2`, `fuel`, `rpolicy`, `unit`, `cplan`, `prog`, `prog'`,
    `Inv`, `vs`, `es`] mp_tac codegen_correct_asm_opt_own_at >> fs[]
QED

Overload cut_gas[local] = ``2 * dimword (:256)``

Overload cut_suffix_steps[local] = ``\ctx prog.
  SUC (SUC (LENGTH (FLAT (MAP fn_insts ctx.ctx_functions))) * (LENGTH prog + 8))``

Triviality codegen_own_cut_protected_within:
  asm_static_wf p /\ code_labels_agree p lo /\
  asm_sym_rel_own lo p env b.as_code b (sym_init b) /\
  asm_run_bounded lo (build_offset_to_pc p) p cut_gas N b /\
  sym_decode_abort T lo (build_offset_to_pc p) p env b.as_code
    ctx b (sym_init b) a out ==>
  sym_protected_within (sym_gas_ok cut_gas) p env b.as_code 1
    (N + 1 + cut_suffix_steps ctx p) (sym_init b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `sym_decode_abort _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[sym_decode_abort_def, sym_steps_mode_def] >> strip_tac >>
  drule_all asm_run_bounded_own_prefix >> strip_tac >>
  irule sym_protected_within_mono >> qexists_tac `nc + cut_suffix_steps ctx p` >>
  conj_tac >- decide_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `sym_gas_ok cut_gas`,
    `n` |-> `nc`, `k` |-> `cut_suffix_steps ctx p`, `h` |-> `1`,
    `t` |-> `scut`, `own` |-> `b.as_code`, `s` |-> `sym_init b`]
    sym_protected_within_prepend)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality asm_opt_run_bounded_own_cases:
  asm_opt_finalizer rp p = SOME q /\ asm_static_wf p ==>
  ?c. !ctx N b.
    b.as_pc = 0 /\
    asm_run_bounded (lo_reloc p q) (build_offset_to_pc p) p cut_gas N b /\
    (label_disciplined_own (asm_data_env q b.as_code) b.as_code p b \/
     ?a out. sym_decode_abort T (lo_reloc p q) (build_offset_to_pc p) p
       (asm_data_env q b.as_code) b.as_code ctx b (sym_init b) a out) ==>
    asm_run_bounded (SND (compute_label_offsets q)) (build_offset_to_pc q)
      q cut_gas (c * (N + 1 + cut_suffix_steps ctx p)) b
Proof
  strip_tac >>
  `asm_static_wf q /\ FILTER is_data_inst q = FILTER is_data_inst p` by
    metis_tac[asm_opt_finalizer_refines_own, asm_refines_own_def] >>
  drule asm_opt_finalizer_within_own >> BETA_TAC >> simp[] >> disch_then assume_tac >>
  qspecl_then [`p`, `q`] mp_tac asm_refines_run_bounded_own >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `c_within` assume_tac) >>
  drule_all asm_opt_finalizer_protected_within >>
  disch_then (qx_choose_then `c_prot` assume_tac) >>
  qexists_tac `MAX c_within c_prot` >> rpt gen_tac >>
  qabbrev_tac `B = N + 1 + cut_suffix_steps ctx p` >>
  qabbrev_tac `env = asm_data_env q b.as_code` >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_data_env_lo_ok (lo_reloc p q) p env b.as_code` by
    (simp[Abbr`env`] >> metis_tac[lo_reloc_data_env]) >>
  `asm_data_env_lo_ok (SND (compute_label_offsets q)) q env b.as_code` by
    simp[Abbr`env`, asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
  qpat_x_assum `label_disciplined_own _ _ _ _ \/ _` strip_assume_tac
  >- (irule asm_run_bounded_mono >> qexists_tac `c_within * N` >> conj_tac
      >- (irule LESS_MONO_MULT2 >> simp[MAX_LE, Abbr`B`]) >>
      qpat_assum `!H k s env lo lo'. _`
        (qspecl_then [`cut_gas`, `N`, `b`, `env`, `lo_reloc p q`,
          `SND (compute_label_offsets q)`] mp_tac) >>
      simp[lo_reloc_code_labels_agree, code_labels_agree_refl]) >>
  `asm_sym_rel_own (lo_reloc p q) p env b.as_code b (sym_init b) /\
   asm_sym_rel_own (SND (compute_label_offsets q)) q env b.as_code b (sym_init b)` by
    simp[asm_sym_rel_own_init] >>
  `sym_protected_within (sym_gas_ok cut_gas) p env b.as_code 1 B (sym_init b)` by
    (mp_tac (Q.INST [`p` |-> `p`, `b` |-> `b`, `ctx` |-> `ctx`,
       `lo` |-> `lo_reloc p q`, `env` |-> `env`, `N` |-> `N`]
       codegen_own_cut_protected_within) >>
     simp[Abbr`B`, lo_reloc_code_labels_agree] >> metis_tac[]) >>
  `sym_protected_within (sym_gas_ok cut_gas) q env b.as_code 1 (c_prot * B) (sym_init b)` by
    (first_x_assum irule >> simp[]) >>
  irule asm_run_bounded_mono >> qexists_tac `c_prot * B` >> conj_tac
  >- (irule LESS_MONO_MULT2 >> simp[MAX_LE, Abbr`B`]) >>
  irule asm_protected_within_run_bounded >>
  simp[code_labels_agree_refl] >>
  qexistsl_tac [`env`, `1`, `b.as_code`, `sym_init b`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  metis_tac[MULT_COMM]
QED

Triviality codegen_empty_refs_label_disciplined:
  generate_context_plan unit.cu_context = SOME cp /\
  codegen_assembly rp unit = SOME p /\ asm_opt_finalizer rp p = SOME q /\
  unit_shape_ok_at ShapeO2 unit /\ codegen_context_obligations Inv unit.cu_context cp /\
  codegen_reachability_package Inv unit.cu_context vs /\
  label_flow_own_ok_at ShapeO2 unit.cu_context /\
  code_end_offset_ok_at ShapeO2 Inv unit.cu_context /\
  sym_unit_static_ok_at ShapeO2 unit /\ unit_data_refs_ok unit /\
  asm_static_wf_tbl p /\ (!l. ~MEM (AsmDataLabel l) p) /\
  code_jump_map_ok p (lo_reloc p q) (build_offset_to_pc p) /\
  codegen_asm_entry_rel_reloc (lo_reloc p q) cp p vs b /\
  b.as_code = vs.vs_code /\ terminates (run_context fuel unit.cu_context vs) ==>
  (label_disciplined_own (asm_data_env q b.as_code) b.as_code p b \/
   ?a out. sym_decode_abort T (lo_reloc p q) (build_offset_to_pc p) p
     (asm_data_env q b.as_code) b.as_code unit.cu_context b (sym_init b) a out)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_static_wf p` by simp[asm_static_wf_iff_tbl] >>
  drule_then assume_tac asm_opt_finalizer_refines_own >>
  `asm_static_wf q /\ FILTER is_data_inst q = FILTER is_data_inst p` by
    fs[asm_refines_own_def] >>
  qabbrev_tac `env = asm_data_env q b.as_code` >>
  drule_all lo_reloc_data_env >> strip_tac >>
  `sym_table_lo_ok (lo_reloc p q) p env` by
    (simp[sym_table_lo_ok_def, MEM_FILTER] >>
     metis_tac[data_label_slots_mem_label, MEM_FILTER]) >>
  SUBGOAL_THEN ``(?v. run_context fuel unit.cu_context vs = Halt v) \/
   (?a v. run_context fuel unit.cu_context vs = Abort a v)`` ASSUME_TAC
  >- (drule_all codegen_entry_asm_sim_state_at >>
      disch_then (qspec_then `fuel` strip_assume_tac) >>
      Cases_on `run_context fuel unit.cu_context vs` >>
      fs[run_context_not_ok, terminates_def]) >>
  drule_then strip_assume_tac sym_own_tbl_no_data_label >>
  mp_tac (Q.SPECL [`ShapeO2`, `build_offset_to_pc p`, `T`, `lo_reloc p q`,
    `b.as_code`, `fuel`, `rp`, `unit`, `cp`, `p`, `Inv`, `vs`, `b`, `env`]
    codegen_label_disciplined_mode_at) >>
  impl_tac >- fs[Abbr`env`, focus_s7_symbolic_context_own_at_def] >>
  simp[label_disciplined_own_tbl_def, label_disciplined_own_def,
       sym_decode_abort_at_def, sym_decode_abort_def, sym_steps_mode_at_def, sym_steps_mode_def] >>
  metis_tac[]
QED

Triviality codegen_opt_run_bounded_own_o2:
  !rp unit cp p q fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rp unit = SOME p /\ asm_opt_finalizer rp p = SOME q /\
    unit_shape_ok_at ShapeO2 unit /\ unit_data_refs_ok unit /\
    opt_bounded_transfer unit p q ==>
  ?N H. !Inv vs b.
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    label_flow_own_ok_at ShapeO2 unit.cu_context /\
    code_end_offset_ok_at ShapeO2 Inv unit.cu_context /\
    sym_unit_static_ok_at ShapeO2 unit /\
    vs.vs_code = assemble q ++ vs.vs_data_section /\ b.as_code = vs.vs_code /\
    codegen_asm_entry_rel_reloc (lo_reloc p q) cp p vs b /\
    venom_run_bounded fuel M unit.cu_context vs /\
    mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs ==>
    asm_frame_prog_ok q /\
    asm_run_bounded (SND (compute_label_offsets q)) (build_offset_to_pc q) q H N b
Proof
  rpt gen_tac >> simp[] >> strip_tac >>
  reverse (Cases_on `asm_static_wf_tbl p`)
  >- (qexistsl_tac [`0`, `0`] >> rpt strip_tac >>
      metis_tac[codegen_context_obligations_def, codegen_asm_static_wf_tbl]) >>
  `asm_frame_prog_ok q` by
    metis_tac[asm_static_wf_tbl_frame_prog_ok, REWRITE_RULE
      [finalizer_correct_own_tbl_def, asm_refines_own_tbl_def, CONJ_ASSOC]
      asm_opt_finalizer_correct_own_tbl] >>
  `code_jump_map_ok p (lo_reloc p q) (build_offset_to_pc p)` by
    metis_tac[codegen_assembly_symbols_ok, code_labels_agree_jump_map_ok,
      lo_reloc_code_labels_agree] >>
  mp_tac (Q.SPECL [`ShapeO2`, `rp`, `unit`, `cp`, `p`, `fuel`, `M`]
    codegen_entry_asm_bounded_run_reloc_at) >>
  simp[] >> disch_then (qx_choosel_then [`N`, `H`] assume_tac) >>
  reverse (Cases_on `unit_data_label_refs unit = []`)
  >- (qpat_x_assum `_ ==> !N H. _` mp_tac >> simp[] >>
      disch_then (qspecl_then [`N`, `H`] (qx_choosel_then [`N'`, `H'`] assume_tac)) >>
      qexistsl_tac [`N'`, `H'`] >> rpt gen_tac >> strip_tac >> simp[] >>
      `b.as_pc = 0` by fs[codegen_asm_entry_rel_reloc_def] >>
      qpat_x_assum `!d s. _` (qspecl_then [`vs.vs_data_section`, `b`] mp_tac) >>
      simp[] >>
      qpat_x_assum `!lo o2pc Inv vs as. _`
        (qspecl_then [`lo_reloc p q`, `build_offset_to_pc p`, `Inv`, `vs`, `b`] mp_tac) >>
      simp[]) >>
  reverse (Cases_on `sym_unit_static_ok_at ShapeO2 unit`)
  >- (qexistsl_tac [`0`, `0`] >> simp[]) >>
  `sym_unit_static_ok unit` by
    (simp[sym_unit_static_ok_def, EVERY_MEM] >> conj_tac
     >- (rpt strip_tac >> rename1 `MEM item ds.ds_items` >>
         Cases_on `item` >> simp[] >>
         `!l. ~MEM l (unit_data_label_refs unit)` by (asm_rewrite_tac[] >> simp[]) >>
         pop_assum (mp_tac o REWRITE_RULE [MEM_unit_data_label_refs]) >> metis_tac[]) >>
     fs[sym_unit_static_ok_at_def]) >>
  `!l. ~MEM (AsmDataLabel l) p` by metis_tac[codegen_assembly_no_data_label] >>
  `asm_static_wf p` by simp[asm_static_wf_iff_tbl] >>
  drule_all asm_opt_run_bounded_own_cases >> disch_then (qx_choose_then `c` assume_tac) >>
  qexistsl_tac [`c * (N + 1 + cut_suffix_steps unit.cu_context p)`, `cut_gas`] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!ctx N b. _` (qspecl_then [`unit.cu_context`, `N`, `b`] irule) >>
  `b.as_pc = 0` by fs[codegen_asm_entry_rel_reloc_def] >>
  `asm_run_bounded (lo_reloc p q) (build_offset_to_pc p) p H N b` by
    (qpat_x_assum `!lo o2pc Inv vs as. _` (qspecl_then
       [`lo_reloc p q`, `build_offset_to_pc p`, `Inv`, `vs`, `b`] mp_tac) >> simp[]) >>
  drule_then assume_tac asm_run_bounded_word_bound >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (Q.INST [`Inv` |-> `Inv`, `cp` |-> `cp`, `fuel` |-> `fuel`,
    `rp` |-> `rp`, `unit` |-> `unit`, `vs` |-> `vs`] codegen_empty_refs_label_disciplined) >>
  fs[venom_run_bounded_def]
QED

Theorem codegen_gas_surplus_asm_opt_own_at:
  !sh rpolicy unit cplan prog prog' fuel M D.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok_at sh unit /\
    (sh = ShapeO2 ==> unit_data_refs_ok unit) /\
    opt_bounded_transfer unit prog prog'
    ==>
    ?g. !g' Inv vs es s op r s'.
      g <= g' /\ wf_state (add_frame_gas g' es) /\
      g' <= frame_gas_left (add_frame_gas g' es) /\
      codegen_context_obligations Inv unit.cu_context cplan /\
      codegen_reachability_package Inv unit.cu_context vs /\
      label_flow_own_ok_at sh unit.cu_context /\ code_end_offset_ok_at sh Inv unit.cu_context /\
      sym_unit_static_ok_at sh unit /\
      vs.vs_code = assemble prog' ++ vs.vs_data_section /\
      codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
        (entry_asm_state vs (add_frame_gas g' es)) /\
      asm_frame_rel prog' vs.vs_data_section (add_frame_gas g' es)
        (entry_asm_state vs (add_frame_gas g' es))
        (add_frame_gas g' es) /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs /\
      frame_inst_at (add_frame_gas g' es) s op /\
      step_inst op s = (r, s') /\ LENGTH s'.contexts = LENGTH s.contexts
      ==>
      r <> INR (SOME OutOfGas) /\ D <= frame_gas_left s'
Proof
  Cases_on `sh` >> rpt gen_tac >> simp[] >> strip_tac
  >- (irule codegen_gas_surplus_asm_opt_own >> metis_tac[]) >>
  drule_all codegen_opt_run_bounded_own_o2 >>
  disch_then (qspecl_then [`fuel`, `M`]
    (qx_choosel_then [`N`, `H`] assume_tac)) >>
  qspecl_then [`H`, `N`, `D`] (qx_choose_then `g` assume_tac)
    asm_frame_gas_surplus >>
  qexists_tac `g` >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `s0 = entry_asm_state vs (add_frame_gas g' es)` >>
  `s0.as_code = vs.vs_code` by simp[Abbr`s0`, entry_asm_state_def] >>
  `asm_frame_prog_ok prog' /\
   asm_run_bounded (SND (compute_label_offsets prog'))
     (build_offset_to_pc prog') prog' H N s0` by
    (qpat_x_assum `!Inv vs as. codegen_context_obligations _ _ _ /\ _ ==> _`
       (qspecl_then [`Inv`, `vs`, `s0`] mp_tac) >> simp[]) >>
  qpat_x_assum `!prog data es0 a e s op r s'. asm_frame_prog_ok _ /\ _ ==> _`
    (qspecl_then [`prog'`, `vs.vs_data_section`, `add_frame_gas g' es`,
                  `s0`, `add_frame_gas g' es`, `s`, `op`, `r`, `s'`] mp_tac) >>
  simp[]
QED

Theorem codegen_gas_sufficient_asm_opt_own_at:
  !sh rpolicy unit cplan prog prog' fuel M.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok_at sh unit /\
    (sh = ShapeO2 ==> unit_data_refs_ok unit) /\
    opt_bounded_transfer unit prog prog'
    ==>
    ?g. !g' Inv vs es.
      g <= g' /\ wf_state es /\
      codegen_context_obligations Inv unit.cu_context cplan /\
      codegen_reachability_package Inv unit.cu_context vs /\
      label_flow_own_ok_at sh unit.cu_context /\ code_end_offset_ok_at sh Inv unit.cu_context /\
      sym_unit_static_ok_at sh unit /\
      vs.vs_code = assemble prog' ++ vs.vs_data_section /\
      codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
        (entry_asm_state vs (add_frame_gas g' es)) /\
      asm_frame_rel prog' vs.vs_data_section (add_frame_gas g' es)
        (entry_asm_state vs (add_frame_gas g' es))
        (add_frame_gas g' es) /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ~(?op. frame_inst_raises (add_frame_gas g' es) OutOfGas op)
Proof
  rpt strip_tac >>
  drule_all codegen_gas_surplus_asm_opt_own_at >>
  disch_then (qspecl_then [`fuel`, `M`, `0`] strip_assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  Cases_on `run_call (add_frame_gas g' es)` >- fs[run_call_eq_tr] >>
  rename1 `run_call _ = SOME res` >> PairCases_on `res` >>
  qexistsl_tac [`res0`, `res1`] >> simp[] >>
  rpt strip_tac >> gvs[frame_inst_raises_def] >>
  `wf_state (add_frame_gas g' es) /\
   g' <= frame_gas_left (add_frame_gas g' es)` by
    metis_tac[add_frame_gas_wf_state, wf_state_frame_gas_left] >>
  `LENGTH s.contexts = LENGTH (add_frame_gas g' es).contexts` by
    fs[frame_inst_at_step] >>
  first_x_assum (qspecl_then [`g'`, `Inv`, `vs`, `es`, `s`, `op`, `s'`]
                   mp_tac) >>
  metis_tac[]
QED

Theorem codegen_correct_static_abort_at:
!sh fuel rpolicy unit cp prog Inv vs es a vs'.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit /\
    codegen_context_obligations_abort Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    (!fn inst l.
      MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
      IS_SOME (FLOOKUP (SND (compute_label_offsets prog)) l)) /\
    initial_ctx_rel cp prog unit.cu_context vs es /\
    run_context fuel unit.cu_context vs = Abort a vs'
    ==>
    (?r es'. run_call es = SOME (r,es') /\
      (frame_resource_starved es r es' \/
       ?exc out lgs. frame_outcome es r es' (SOME exc) out lgs)) /\
    call_requests es <<= vs'.vs_requests
Proof
  cheat
QED

Theorem codegen_entry_asm_sim_abort_asm_opt_own_at:
  !sh fuel rpolicy unit cp prog prog' Inv vs s a vs'.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok_at sh unit /\
    codegen_context_obligations_abort Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    (!fn inst l.
      MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
      IS_SOME (FLOOKUP (SND (compute_label_offsets prog)) l)) /\
    label_flow_own_ok_at sh unit.cu_context /\
    code_end_offset_ok_at sh
      (\ctx fn inst s. Inv ctx fn inst s /\ ~in_static_abort_prefix fn s)
      unit.cu_context /\ sym_unit_static_ok_at sh unit /\
    (sh = ShapeO2 ==> unit_data_refs_ok unit) /\
    opt_result_transfer unit prog prog' s /\
    vs.vs_code = assemble prog' ++ vs.vs_data_section /\
    s.as_code = assemble prog' ++ vs.vs_data_section /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cp prog vs s /\
    run_context fuel unit.cu_context vs = Abort a vs' ==>
    ?n ast.
      (asm_steps (SND (compute_label_offsets prog'))
         (build_offset_to_pc prog') prog' n s =
           AsmRevert ast \/
       asm_steps (SND (compute_label_offsets prog'))
         (build_offset_to_pc prog') prog' n s =
           AsmFault ast) /\
      ast.as_requests <<= vs'.vs_requests
Proof
  cheat
QED

Theorem codegen_correct_static_abort_asm_opt_own_at:
  !sh fuel rpolicy unit cp prog prog' Inv vs es a vs'.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok_at sh unit /\
    codegen_context_obligations_abort Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    (!fn inst l.
      MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
      IS_SOME (FLOOKUP (SND (compute_label_offsets prog)) l)) /\
    label_flow_own_ok_at sh unit.cu_context /\
    code_end_offset_ok_at sh
      (\ctx fn inst s. Inv ctx fn inst s /\ ~in_static_abort_prefix fn s)
      unit.cu_context /\ sym_unit_static_ok_at sh unit /\
    (sh = ShapeO2 ==> unit_data_refs_ok unit) /\
    opt_result_transfer unit prog prog' (entry_asm_state vs es) /\
    vs.vs_code = assemble prog' ++ vs.vs_data_section /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cp prog vs
      (entry_asm_state vs es) /\
    asm_frame_rel prog' vs.vs_data_section es
      (entry_asm_state vs es) es /\
    run_context fuel unit.cu_context vs = Abort a vs' ==>
    (?r es'. run_call es = SOME (r,es') /\
      (frame_resource_starved es r es' \/
       ?exc out lgs. frame_outcome es r es' (SOME exc) out lgs)) /\
    call_requests es <<= vs'.vs_requests
Proof
  cheat
QED

(* Prints each text's free variables and the theory of every constant in it. *)
val _ =
  let
    fun report (name, th) =
      let
        val tm = concl th
        val consts = HOLset.listItems
          (List.foldl (fn (c, s) => HOLset.add (s, c))
             (HOLset.empty String.compare)
             (map (fn c => let val {Name, Thy, ...} = dest_thy_const c
                           in Thy ^ "$" ^ Name end)
                  (find_terms is_const tm)))
      in
        print ("TEXT " ^ name ^ "\nFREE VARS: [" ^
          String.concatWith ", " (map (fst o dest_var) (free_vars tm)) ^ "]\n");
        print ("CONSTANTS: " ^ String.concatWith " " consts ^ "\n")
      end
  in
    List.app report [
      ("gen_fn_sim_abort_at_reloc_def", gen_fn_sim_abort_at_reloc_def),
      ("gen_fn_frame_sim_abort_at_reloc_def", gen_fn_frame_sim_abort_at_reloc_def),
      ("codegen_entry_asm_sim_state_at", codegen_entry_asm_sim_state_at),
      ("gen_fn_sim_abort_at_reloc_specialize", gen_fn_sim_abort_at_reloc_specialize),
      ("gen_fn_frame_sim_abort_at_reloc_specialize", gen_fn_frame_sim_abort_at_reloc_specialize),
      ("sym_own_tbl_no_data_label", sym_own_tbl_no_data_label),
      ("codegen_correct_asm_opt_own_at", codegen_correct_asm_opt_own_at),
      ("codegen_gas_surplus_asm_opt_own_at", codegen_gas_surplus_asm_opt_own_at),
      ("codegen_gas_sufficient_asm_opt_own_at", codegen_gas_sufficient_asm_opt_own_at),
      ("codegen_correct_static_abort_at", codegen_correct_static_abort_at),
      ("codegen_entry_asm_sim_abort_asm_opt_own_at", codegen_entry_asm_sim_abort_asm_opt_own_at),
      ("codegen_correct_static_abort_asm_opt_own_at", codegen_correct_static_abort_asm_opt_own_at)]
  end
