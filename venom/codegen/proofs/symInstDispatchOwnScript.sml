(* Shared finite instruction-family assembly, over either symbolic machine. *)
Theory symInstDispatchOwn
Ancestors
  symInstPieces symZeroInstSim symInstEmissionOwn symGeneratedAssignOwn
  symGeneratedZeroOwn symEmitSim codegenSymRel stackPlanGen
  fnPlanLineageInventory venomWf asmIR venomInst codegenSymO2Mode codegenSymStaticAt
  symShuffleSim

Theorem istore_operand_shape:
  inst.inst_opcode = ISTORE /\ inst_wf inst ==>
  ?dst value. inst.inst_operands = [dst; value] /\
    compute_operands inst = [dst; value]
Proof
  strip_tac >> gvs[inst_wf_def, listTheory.LENGTH_EQ_NUM_compute] >>
  simp[compute_operands_def, python_stack_operands_def, ir_specific_operand_order_def]
QED

Theorem assertion_operand_shape:
  (inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE) /\
  inst_wf inst ==>
  ?cond. inst.inst_operands = [cond] /\ compute_operands inst = [cond]
Proof
  strip_tac >> gvs[inst_wf_def, listTheory.LENGTH_EQ_NUM_compute] >>
  simp[compute_operands_def, python_stack_operands_def, ir_specific_operand_order_def]
QED

Triviality sym_non_bump_dispatch_cases_at:
  ~is_pre_codegen_opcode inst.inst_opcode /\
  ~is_terminator inst.inst_opcode /\ ~is_param_opcode inst.inst_opcode /\
  inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> BUMP /\
  fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
  (inst.inst_opcode = LOG ==>
    ?tc args. inst.inst_operands = Lit tc :: args /\ w2n tc <= 4) /\
  step_inst fuel ctx inst vs = OK vs' ==>
  !P.
  ((!name. venom_to_evm_name inst.inst_opcode = SOME name /\
       inst.inst_opcode <> ASSERT_UNREACHABLE ==> P) /\
   (inst.inst_opcode = ASSIGN ==> P) /\
   (inst.inst_opcode = PHI ==> P) /\
   (inst.inst_opcode = NOP ==> P) /\
   (!bound x. inst.inst_opcode = INITIAL_FMP /\ inst.inst_operands = [Lit bound] /\
       inst.inst_outputs = [x] ==> P) /\
   (!dst value. inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst;value] /\
       compute_operands inst = [dst;value] ==> P) /\
   (!cond. inst.inst_opcode = ASSERT /\ inst.inst_operands = [cond] /\
       compute_operands inst = [cond] ==> P) /\
   (!cond. inst.inst_opcode = ASSERT_UNREACHABLE /\ inst.inst_operands = [cond] /\
       compute_operands inst = [cond] ==> P) /\
   (!tc selected. inst.inst_opcode = LOG /\ inst.inst_operands = Lit tc :: selected /\
       w2n tc <= 4 /\ compute_operands inst = selected ==> P) /\
   (sh = ShapeO2 /\ inst.inst_opcode = OFFSET ==> P)) ==> P
Proof
  strip_tac >> gen_tac >> strip_tac >>
  drule_all sym_shaped_prepared_emission_families >>
  simp[optionTheory.IS_SOME_EXISTS, listTheory.MEM] >> strip_tac
  >- metis_tac[venom_to_evm_name_def, optionTheory.NOT_SOME_NONE]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- (qpat_x_assum `inst_wf inst` mp_tac >>
      simp[inst_wf_def, listTheory.LENGTH_EQ_1] >> metis_tac[])
  >- metis_tac[istore_operand_shape]
  >- metis_tac[assertion_operand_shape]
  >- metis_tac[assertion_operand_shape]
  >- (`?tc selected. inst.inst_operands = Lit tc :: selected /\ w2n tc <= 4 /\
         compute_operands inst = selected` by
        (qpat_x_assum `inst.inst_opcode = LOG ==> _` mp_tac >> simp[] >>
         strip_tac >> simp[compute_operands_def]) >> metis_tac[]) >> metis_tac[]
QED

val sym_non_bump_dispatch_cases =
  PURE_REWRITE_RULE [o2UnitShapeDefsTheory.fn_shape_ok_at_o1,
    AND_CLAUSES, IMP_CLAUSES, TypeBase.distinct_of ``:shape_level``]
    (Q.INST [`sh` |-> `ShapeO1`] sym_non_bump_dispatch_cases_at)

Theorem sym_non_bump_inst_symbolic_run:
  !fuel ctx cp lo o2pc prog liveness dfg cfg fn inst next_liveness
   is_halting next_is_term bb_label base ps vs as ops ps' r ra rest mem0
   env ret srest labs0 ss.
    lo = SND (compute_label_offsets prog) /\
    o2pc = build_offset_to_pc prog /\
    inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
    (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
    source_memory_reads_disjoint cp inst vs /\
    context_source_memory_writes_disjoint cp inst vs /\
    opaque_use_ok fn /\ ~is_param_opcode inst.inst_opcode /\
    MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
    r.sr_spill_base <= ps'.ps_alloc.sa_spill_base /\
    ps'.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    generated_plan_state_wf_marked base ps /\ codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\ ~is_terminator inst.inst_opcode /\ inst_wf inst /\
    (inst.inst_opcode = LOG ==>
     ?tc args. inst.inst_operands = Lit tc :: args /\ w2n tc <= 4) /\
    (inst.inst_opcode = ASSERT ==> IS_SOME (FLOOKUP lo "revert")) /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      IS_SOME (stack_get_depth op ps.ps_stack) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
    (!lbl i. i < LENGTH (execute_plan cp.cp_initial_fmp ops) /\
             EL i (execute_plan cp.cp_initial_fmp ops) = AsmLabel lbl ==>
             ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
                   FLOOKUP o2pc off = SOME (as.as_pc + i)) /\
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op (frame_view fn ra vs) =
          operand_val (frame_view fn ra vs) lo op) /\
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\ operand_equiv dfg op at ==>
             operand_val (frame_view fn ra vs) lo op =
             operand_val (frame_view fn ra vs) lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T) inst.inst_outputs) /\
    (!dist prev val_op.
       inst.inst_opcode = PHI /\
       stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
         ps.ps_stack = SOME dist /\ vs.vs_prev_bb = SOME prev /\
       resolve_phi prev inst.inst_operands = SOME val_op ==>
       operand_val (frame_view fn ra vs) lo (stack_peek dist ps.ps_stack) =
         eval_operand val_op (frame_view fn ra vs)) /\
    EVERY (\s. case s of SOSpill off => off < dimword(:256)
      | SORestore off => off < dimword(:256) | _ => T) ops /\
    (!off. MEM (SORestore off) ops ==> off < dimword (:256)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps = SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp ops) /\
    dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok fn /\
    label_flow_ok ctx /\
    (!dst x sz w off. inst.inst_opcode = CODECOPY /\
      inst.inst_operands = [dst; Var x; sz] /\ code_end_var fn x /\
      eval_operand (Var x) vs = SOME w /\
      FLOOKUP (SND (compute_label_offsets prog)) "code_end" = SOME off ==>
      w2n (w - n2w off) < dimword (:256) DIV 2) /\
    sym_data_label prog env "code_end" /\
    (MEM (Label "runtime_begin") inst.inst_operands ==>
     sym_data_label prog env "runtime_begin") /\ asm_static_wf prog /\
    sym_frame_inv prog env ctx cp fn ret srest labs0 ps as ss /\
    inst.inst_opcode <> BUMP ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' ==>
      ?ss'. sym_steps prog env
        (LENGTH (execute_plan cp.cp_initial_fmp ops) -
          (if inst.inst_opcode = ASSERT_UNREACHABLE then 1 else 0)) ss = SymOK ss' /\
        sym_kinds_ok cp fn ret srest ps' ss' /\
        (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
          FLOOKUP ss'.sym_mem_labels b = FLOOKUP labs0 b)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  rename1 `MEM r cplan.cp_regions` >>
  rename1 `generated_plan_state_wf_marked sb ps` >>
  `!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled` by
    (rpt strip_tac >>
     qpat_assum `!op. _ ==> IS_SOME (stack_get_depth _ _) \/ _`
       (drule_all_then strip_assume_tac) >>
     fs[stack_get_depth_is_some, finite_mapTheory.FLOOKUP_DEF, COND_RAND]) >>
  `~is_pre_codegen_opcode inst.inst_opcode` by
    metis_tac[generate_inst_plan_pre_codegen_none, optionTheory.NOT_SOME_NONE] >>
  `sym_kinds_ok cplan fn ret srest ps ss /\ ss.sym_base.as_pc = as.as_pc /\
   asm_sym_rel prog env as ss /\
   (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
     FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b)` by
    (fs[sym_frame_inv_def] >> metis_tac[asmSymBridgeTheory.asm_sym_rel_pc]) >>
  drule_at (Pat `step_inst _ _ _ _ = _`) sym_non_bump_dispatch_cases >>
  disch_then irule >> rpt conj_tac
  >~ [`!name. venom_to_evm_name _ = SOME name /\ _ ==> _`] >-
    (rpt strip_tac >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`
       (mp_then (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`) mp_tac
         sym_named_inst_symbolic_run) >>
     disch_then (fn th => drule_all th) >> simp[])
  >~ [`inst.inst_opcode = ASSIGN ==> _`] >-
    (strip_tac >> drule_all_then strip_assume_tac sym_generated_assign_sim >>
     simp[] >> metis_tac[])
  >~ [`inst.inst_opcode = PHI ==> _`] >-
    (strip_tac >> drule_all_then strip_assume_tac sym_generated_phi_sim >>
     simp[] >> metis_tac[])
  >~ [`inst.inst_opcode = NOP ==> _`] >-
    (strip_tac >> drule_all_then strip_assume_tac sym_generated_nop_sim >>
     simp[] >> metis_tac[])
  >~ [`!bound x. inst.inst_opcode = INITIAL_FMP /\ inst.inst_operands = [Lit bound] /\ inst.inst_outputs = [x] ==> _`] >-
    (rpt strip_tac >> drule_all symInstPiecesFactsTheory.initial_fmp_plan_decompose >> strip_tac >>
     qabbrev_tac `emitted = ps with ps_stack := stack_push (Var x) ps.ps_stack` >>
     `deepResidualBudget$plan_state_residual_wf_marked sb [] 0 ps` by
       (drule deepResidualSimTheory.generated_plan_state_wf_marked_residual_nil >>
        simp[deepResidualBudgetTheory.plan_state_residual_wf_marked_def,
          deepResidualBudgetTheory.residual_budget_wf_marked_def]) >>
     `generated_plan_state_wf_marked sb emitted` by
       (irule deepResidualSimTheory.materialised_emit_resources_marked >>
        qexistsl [`0`, `inst.inst_outputs`, `ps`, `[]`] >>
        simp[Abbr `emitted`, stackModelTheory.stack_pop_def]) >>
     `(if inst.inst_outputs = [] \/ is_halting then ([],emitted)
       else popmany_plan (MAP Var (FILTER (\out. ~MEM out next_liveness) inst.inst_outputs)) emitted) = (pops,ps8) /\
      (if FILTER (\out. MEM out next_liveness) inst.inst_outputs = [] then ([],ps8)
       else optimistic_swap_plan dfg inst next_liveness next_is_term ps8) = (opts,ps9)` by
       (Cases_on `MEM x next_liveness` >> gvs[]) >>
     drule_at (Pat `generated_plan_state_wf_marked sb emitted`) symInstPiecesFactsTheory.sym_regular_postfix_applicability >>
     disch_then (drule_at (Pat `_ = (pops,ps8)`)) >>
     disch_then (drule_at (Pat `_ = (opts,ps9)`)) >>
     disch_then (drule_at (Pat `ps' = release_dead_spills _ _`)) >>
     disch_then (drule_at (Pat `MEM r cplan.cp_regions`)) >>
     disch_then (qspecl_then [`fn.fn_name`, `ctx`] mp_tac) >> simp[] >> strip_tac >>
     `!off. MEM (SOSpill off) (pops ++ opts) ==> off < dimword (:256)` by
       (rpt strip_tac >>
        `MEM (SOSpill off) ops` by fs[] >>
        qpat_assum `EVERY _ ops` (mp_tac o REWRITE_RULE[listTheory.EVERY_MEM]) >>
        disch_then (qspec_then `SOSpill off` mp_tac) >> simp[]) >>
     `ssa_form fn` by fs[codegen_ready_fn_def] >>
     `asm_block_at prog ss.sym_base.as_pc
       (execute_plan cplan.cp_initial_fmp ([SOInitialFmp (w2n bound)] ++ (pops ++ opts)))` by fs[] >>
     `emitted = ps with ps_stack := stack_push (Var x) ps.ps_stack` by simp[Abbr `emitted`] >>
     drule_at (Pat `asm_sym_rel _ _ _ _`)
       (Q.INST [`R` |-> `closure_spill_byte ctx cplan fn.fn_name`]
         sym_initial_fmp_generated_cleanup) >>
     disch_then (drule_at (Pat `sym_kinds_ok _ _ _ _ ps ss`)) >>
     disch_then (drule_at (Pat `asm_block_at _ ss.sym_base.as_pc _`)) >>
     disch_then (drule_at (Pat `emitted = _`)) >>
     disch_then (drule_at (Pat `_ = (pops,ps8)`)) >>
     disch_then (drule_at (Pat `_ = (opts,ps9)`)) >>
     disch_then (drule_at (Pat `ps' = release_dead_spills _ _`)) >>
     simp[] >> strip_tac >> metis_tac[])
  >~ [`!dst value. inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst;value] /\ compute_operands inst = [dst;value] ==> _`] >-
    (rpt strip_tac >> simp[] >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`
       (mp_then (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`) mp_tac
         sym_istore_inst_symbolic_run) >>
     disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `sym_frame_inv _ _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `generated_plan_state_wf_marked _ _`)) >>
     disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >>
     disch_then irule >> gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >~ [`!cond. inst.inst_opcode = ASSERT /\ inst.inst_operands = [cond] /\ compute_operands inst = [cond] ==> _`] >-
    (rpt strip_tac >> simp[] >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`
       (mp_then (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`) mp_tac
         sym_assert_inst_symbolic_run) >>
     disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `sym_frame_inv _ _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `generated_plan_state_wf_marked _ _`)) >>
     disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >>
     disch_then irule >> gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >~ [`!cond. inst.inst_opcode = ASSERT_UNREACHABLE /\ inst.inst_operands = [cond] /\ compute_operands inst = [cond] ==> _`] >-
    (rpt strip_tac >> simp[] >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`
       (mp_then (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`) mp_tac
         sym_assert_unreachable_inst_symbolic_run) >>
     disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `sym_frame_inv _ _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `generated_plan_state_wf_marked _ _`)) >>
     disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >>
     disch_then irule >> gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >~ [`!tc selected. inst.inst_opcode = LOG /\ inst.inst_operands = Lit tc :: selected /\ w2n tc <= 4 /\ compute_operands inst = selected ==> _`] >-
    (rpt strip_tac >> simp[] >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`
       (mp_then (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`) mp_tac
         sym_log_inst_symbolic_run) >>
     disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `sym_frame_inv _ _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `generated_plan_state_wf_marked _ _`)) >>
     disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >>
     disch_then irule >> gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[] >> qexists `fn` >> simp[]
QED

Triviality sym_offset_inst_symbolic_run:
  inst.inst_opcode = OFFSET /\ inst_wf inst /\
  ssa_form fn /\ retpc_shape_ok fn /\ MEM inst (fn_insts fn) /\
  generate_inst_plan lv dfg cfg fn inst nl halt term lbl ps = SOME (ops,qs) /\
  asm_block_at prog ss.sym_base.as_pc (execute_plan fmp ops) /\
  sym_kinds_ok_at ShapeO2 cplan fn ret srest ps ss ==>
  ?ss'. sym_steps_mode_at ShapeO2 allow_own prog env own (LENGTH (execute_plan fmp ops)) ss = SymOK ss' /\
    sym_kinds_ok_at ShapeO2 cplan fn ret srest qs ss' /\ ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  strip_tac >> drule_all venomWfTheory.inst_wf_offset_shape >>
  disch_then (qx_choosel_then [`delta`, `label`, `out`] strip_assume_tac) >>
  `ops = [SOPushOfst label (w2n delta)] /\
   qs = ps with ps_stack := stack_push (Var out) ps.ps_stack` by
    gvs[generate_inst_plan_def, generate_offset_plan_def, is_pre_codegen_opcode_def] >>
  `data_ptr_var fn label (delta = 0w) out` by
    (irule (cj 1 codegenO2VarsTheory.data_ptr_var_rules) >> metis_tac[listTheory.MEM]) >>
  `~retpc_var fn out` by metis_tac[data_ptr_var_not_retpc_var] >>
  `op_kind_ok_at ShapeO2 fn ret (Var out) (Lab label (w2n delta))` by
    (simp[op_kind_ok_at_def, data_ptr_at_def, stackPlanGenTheory.dead_stack_marker_def] >>
     conj_tac >- (qexistsl [`label`, `delta = 0w`] >> simp[]) >>
     qexists `delta = 0w` >> simp[wordsTheory.w2n_lt]) >>
  `asm_block_at prog ss.sym_base.as_pc [AsmPushOfst label (w2n delta)]` by
    fs[planExecTheory.execute_plan_def, planExecTheory.exec_stack_op_def] >>
  drule sym_steps_single >>
  disch_then (qspec_then `env` mp_tac) >>
  simp[asmSymSemTheory.sym_step_def, asmSymSemTheory.sym_push_lab_def,
       asmSymSemTheory.sym_set_stack_def] >> strip_tac >>
  drule_then (qspecl_then [`ShapeO2`, `own`, `allow_own`] assume_tac) sym_steps_at_from_canonical >>
  simp[planExecTheory.execute_plan_def, planExecTheory.exec_stack_op_def] >>
  fs[sym_kinds_ok_at_def,
     stackModelTheory.stack_push_def, listTheory.REVERSE_SNOC] >>
  metis_tac[]
QED

Theorem sym_non_bump_inst_symbolic_run_own_at:
  !allow_own own fuel ctx cp lo o2pc prog liveness dfg cfg fn inst next_liveness
   is_halting next_is_term bb_label base ps vs as ops ps' r ra rest mem0
   env ret srest labs0 ss.
    code_jump_map_ok prog lo o2pc /\
    inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
    (inst.inst_opcode = CODESIZE ==> allow_own) /\
    (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
    source_memory_reads_disjoint cp inst vs /\
    context_source_memory_writes_disjoint cp inst vs /\
    opaque_use_ok fn /\ ~is_param_opcode inst.inst_opcode /\
    MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
    r.sr_spill_base <= ps'.ps_alloc.sa_spill_base /\
    ps'.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    generated_plan_state_wf_marked base ps /\ codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\ ~is_terminator inst.inst_opcode /\ inst_wf inst /\
    (inst.inst_opcode = LOG ==>
     ?tc args. inst.inst_operands = Lit tc :: args /\ w2n tc <= 4) /\
    (inst.inst_opcode = ASSERT ==> IS_SOME (FLOOKUP lo "revert")) /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      IS_SOME (stack_get_depth op ps.ps_stack) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
    (!lbl i. i < LENGTH (execute_plan cp.cp_initial_fmp ops) /\
             EL i (execute_plan cp.cp_initial_fmp ops) = AsmLabel lbl ==>
             ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
                   FLOOKUP o2pc off = SOME (as.as_pc + i)) /\
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op (frame_view fn ra vs) =
          operand_val (frame_view fn ra vs) lo op) /\
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\ operand_equiv dfg op at ==>
             operand_val (frame_view fn ra vs) lo op =
             operand_val (frame_view fn ra vs) lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T) inst.inst_outputs) /\
    (!dist prev val_op.
       inst.inst_opcode = PHI /\
       stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
         ps.ps_stack = SOME dist /\ vs.vs_prev_bb = SOME prev /\
       resolve_phi prev inst.inst_operands = SOME val_op ==>
       operand_val (frame_view fn ra vs) lo (stack_peek dist ps.ps_stack) =
         eval_operand val_op (frame_view fn ra vs)) /\
    EVERY (\s. case s of SOSpill off => off < dimword(:256)
      | SORestore off => off < dimword(:256) | _ => T) ops /\
    (!off. MEM (SORestore off) ops ==> off < dimword (:256)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps = SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp ops) /\
    dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn /\
    (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\
    (case sh of
       ShapeO1 => sym_data_label prog env "code_end" /\
         (MEM (Label "runtime_begin") inst.inst_operands ==>
          sym_data_label prog env "runtime_begin")
     | ShapeO2 => !l.
         MEM (Label l) inst.inst_operands \/
         (?x z. MEM (Var x) inst.inst_operands /\ data_ptr_var fn l z x) ==>
         sym_data_label prog env l) /\
    (case sh of
       ShapeO1 => !dst x sz w off. inst.inst_opcode = CODECOPY /\
         inst.inst_operands = [dst; Var x; sz] /\ code_end_var fn x /\
         eval_operand (Var x) vs = SOME w /\ FLOOKUP lo "code_end" = SOME off ==>
         w2n (w - n2w off) < dimword (:256) DIV 2
     | ShapeO2 => !dst x sz l z w off. inst.inst_opcode = CODECOPY /\
         inst.inst_operands = [dst; Var x; sz] /\ data_ptr_var fn l z x /\
         eval_operand (Var x) vs = SOME w /\ FLOOKUP lo l = SOME off ==>
         w2n (w - n2w off) < dimword (:256) DIV 2) /\ asm_static_wf_tbl prog /\
    sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps as ss /\
    inst.inst_opcode <> BUMP ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' ==>
      ?ss'. sym_steps_mode_at sh allow_own prog env own
        (LENGTH (execute_plan cp.cp_initial_fmp ops) -
          (if inst.inst_opcode = ASSERT_UNREACHABLE then 1 else 0)) ss = SymOK ss' /\
        sym_kinds_ok_at sh cp fn ret srest ps' ss' /\
        (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
          FLOOKUP ss'.sym_mem_labels b = FLOOKUP labs0 b)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  rename1 `MEM r cplan.cp_regions` >>
  rename1 `generated_plan_state_wf_marked sb ps` >>
  `!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled` by
    (rpt strip_tac >>
     qpat_assum `!op. _ ==> IS_SOME (stack_get_depth _ _) \/ _`
       (drule_all_then strip_assume_tac) >>
     fs[stack_get_depth_is_some, finite_mapTheory.FLOOKUP_DEF, COND_RAND]) >>
  `~is_pre_codegen_opcode inst.inst_opcode` by
    metis_tac[generate_inst_plan_pre_codegen_none, optionTheory.NOT_SOME_NONE] >>
  `sym_kinds_ok_at sh cplan fn ret srest ps ss /\ ss.sym_base.as_pc = as.as_pc /\
   asm_sym_rel_own_at sh lo prog env own as ss /\
   (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
     FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b)` by
    (fs[sym_frame_inv_own_at_def] >>
     Cases_on `sh` >> fs[asm_sym_rel_own_at_def] >>
     metis_tac[asmSymForwardOwnTheory.asm_sym_rel_own_pc]) >>
  drule_at (Pat `step_inst _ _ _ _ = _`) sym_non_bump_dispatch_cases_at >>
  disch_then (drule_at (Pat `fn_shape_ok_at sh fn`)) >>
  disch_then irule >> rpt conj_tac
  >~ [`!name. venom_to_evm_name _ = SOME name /\ _ ==> _`] >-
    (rpt strip_tac >>
     qspecl_then
       [`allow_own`, `own`, `fuel`, `ctx`, `cplan`, `lo`, `o2pc`, `prog`,
        `liveness`, `dfg`, `cfg`, `fn`, `inst`, `next_liveness`, `is_halting`,
        `next_is_term`, `bb_label`, `sb`, `ps`, `vs`, `as`, `ops`, `ps'`,
        `r`, `ra`, `rest`, `mem0`, `env`, `ret`, `srest`, `labs0`, `ss`, `name`]
       mp_tac (Q.INST [`sh` |-> `sh`] symInstNamedOwnTheory.sym_named_inst_symbolic_run_own_at) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >> simp[])
  >~ [`inst.inst_opcode = ASSIGN ==> _`] >-
    (strip_tac >> drule_all_then strip_assume_tac sym_generated_assign_sim_mode_at >>
     simp[] >> metis_tac[])
  >~ [`inst.inst_opcode = PHI ==> _`] >-
    (strip_tac >>
     `label_flow_own_ok_at sh ctx` by
       (Cases_on `allow_own` >> gvs[] >>
        metis_tac[codegenSymOwnRelTheory.label_flow_ok_imp_label_flow_own_ok]) >>
     drule_all_then strip_assume_tac sym_generated_phi_sim_mode_at >>
     simp[] >> metis_tac[])
  >~ [`inst.inst_opcode = NOP ==> _`] >-
    (strip_tac >> drule_all_then strip_assume_tac sym_generated_nop_sim_mode_at >>
     simp[] >> metis_tac[])
  >~ [`!bound x. inst.inst_opcode = INITIAL_FMP /\ inst.inst_operands = [Lit bound] /\ inst.inst_outputs = [x] ==> _`] >-
    (rpt strip_tac >> drule_all symInstPiecesFactsTheory.initial_fmp_plan_decompose >> strip_tac >>
     qabbrev_tac `emitted = ps with ps_stack := stack_push (Var x) ps.ps_stack` >>
     `deepResidualBudget$plan_state_residual_wf_marked sb [] 0 ps` by
       (drule deepResidualSimTheory.generated_plan_state_wf_marked_residual_nil >>
        simp[deepResidualBudgetTheory.plan_state_residual_wf_marked_def,
          deepResidualBudgetTheory.residual_budget_wf_marked_def]) >>
     `generated_plan_state_wf_marked sb emitted` by
       (irule deepResidualSimTheory.materialised_emit_resources_marked >>
        qexistsl [`0`, `inst.inst_outputs`, `ps`, `[]`] >>
        simp[Abbr `emitted`, stackModelTheory.stack_pop_def]) >>
     `(if inst.inst_outputs = [] \/ is_halting then ([],emitted)
       else popmany_plan (MAP Var (FILTER (\out. ~MEM out next_liveness) inst.inst_outputs)) emitted) = (pops,ps8) /\
      (if FILTER (\out. MEM out next_liveness) inst.inst_outputs = [] then ([],ps8)
       else optimistic_swap_plan dfg inst next_liveness next_is_term ps8) = (opts,ps9)` by
       (Cases_on `MEM x next_liveness` >> gvs[]) >>
     drule_at (Pat `generated_plan_state_wf_marked sb emitted`) symInstPiecesFactsTheory.sym_regular_postfix_applicability >>
     disch_then (drule_at (Pat `_ = (pops,ps8)`)) >>
     disch_then (drule_at (Pat `_ = (opts,ps9)`)) >>
     disch_then (drule_at (Pat `ps' = release_dead_spills _ _`)) >>
     disch_then (drule_at (Pat `MEM r cplan.cp_regions`)) >>
     disch_then (qspecl_then [`fn.fn_name`, `ctx`] mp_tac) >> simp[] >> strip_tac >>
     `!off. MEM (SOSpill off) (pops ++ opts) ==> off < dimword (:256)` by
       (rpt strip_tac >>
        `MEM (SOSpill off) ops` by fs[] >>
        qpat_assum `EVERY _ ops` (mp_tac o REWRITE_RULE[listTheory.EVERY_MEM]) >>
        disch_then (qspec_then `SOSpill off` mp_tac) >> simp[]) >>
     `ssa_form fn` by fs[codegen_ready_fn_def] >>
     `asm_block_at prog ss.sym_base.as_pc
       (execute_plan cplan.cp_initial_fmp ([SOInitialFmp (w2n bound)] ++ (pops ++ opts)))` by fs[] >>
     `emitted = ps with ps_stack := stack_push (Var x) ps.ps_stack` by simp[Abbr `emitted`] >>
     drule_at (Pat `asm_sym_rel_own_at sh _ _ _ _ _ _`)
       (Q.INST [`R` |-> `closure_spill_byte ctx cplan fn.fn_name`]
         symInstStoreInitOwnTheory.sym_initial_fmp_generated_cleanup_own_at) >>
     disch_then (drule_at (Pat `sym_kinds_ok_at sh _ _ _ _ ps ss`)) >>
     disch_then (drule_at (Pat `asm_block_at _ ss.sym_base.as_pc _`)) >>
     disch_then (drule_at (Pat `emitted = _`)) >>
     disch_then (drule_at (Pat `_ = (pops,ps8)`)) >>
     disch_then (drule_at (Pat `_ = (opts,ps9)`)) >>
     disch_then (drule_at (Pat `ps' = release_dead_spills _ _`)) >>
     disch_then (drule_at (Pat `code_jump_map_ok _ _ _`)) >>
     disch_then (qspecl_then [`ctx`, `allow_own`] mp_tac) >>
     simp[] >> strip_tac >> metis_tac[])
  >~ [`!dst value. inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst;value] /\ compute_operands inst = [dst;value] ==> _`] >-
    (rpt strip_tac >> simp[] >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`
       (mp_then (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`) mp_tac
         symInstStoreInitOwnTheory.sym_istore_inst_symbolic_run_own_at) >>
     disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `sym_frame_inv_own_at sh _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `generated_plan_state_wf_marked _ _`)) >>
     disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >>
     disch_then (drule_at (Pat `code_jump_map_ok _ _ _`)) >>
     disch_then irule >> gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >~ [`!cond. inst.inst_opcode = ASSERT /\ inst.inst_operands = [cond] /\ compute_operands inst = [cond] ==> _`] >-
    (rpt strip_tac >> simp[] >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`
       (mp_then (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`) mp_tac
         symInstAssertOwnTheory.sym_assert_inst_symbolic_run_own_at) >>
     disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `sym_frame_inv_own_at sh _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `generated_plan_state_wf_marked _ _`)) >>
     disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >>
     disch_then (drule_at (Pat `code_jump_map_ok _ _ _`)) >>
     disch_then irule >> gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >~ [`!cond. inst.inst_opcode = ASSERT_UNREACHABLE /\ inst.inst_operands = [cond] /\ compute_operands inst = [cond] ==> _`] >-
    (rpt strip_tac >> simp[] >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`
       (mp_then (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`) mp_tac
         symInstAssertOwnTheory.sym_assert_unreachable_inst_symbolic_run_own_at) >>
     disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `sym_frame_inv_own_at sh _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `generated_plan_state_wf_marked _ _`)) >>
     disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >>
     disch_then (drule_at (Pat `code_jump_map_ok _ _ _`)) >>
     disch_then irule >> gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >~ [`!tc selected. inst.inst_opcode = LOG /\ inst.inst_operands = Lit tc :: selected /\ w2n tc <= 4 /\ compute_operands inst = selected ==> _`] >-
    (rpt strip_tac >> simp[] >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`
       (mp_then (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`) mp_tac
         symInstLogOwnTheory.sym_log_inst_symbolic_run_own_at) >>
     disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `sym_frame_inv_own_at sh _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `generated_plan_state_wf_marked _ _`)) >>
     disch_then (drule_at (Pat `MEM _ _.cp_regions`)) >>
     disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >>
     disch_then (drule_at (Pat `code_jump_map_ok _ _ _`)) >>
     disch_then irule >> gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >~ [`sh = ShapeO2 /\ inst.inst_opcode = OFFSET ==> _`] >-
    (strip_tac >> simp[] >>
     `ssa_form fn /\ retpc_shape_ok fn` by
       (qpat_assum `codegen_ready_fn fn`
          (strip_assume_tac o REWRITE_RULE [codegen_ready_fn_def]) >>
        fs[o2UnitShapePropsTheory.fn_shape_ok_at_components]) >>
     `asm_block_at prog ss.sym_base.as_pc (execute_plan cplan.cp_initial_fmp ops)` by simp[] >>
     qpat_x_assum `sh = ShapeO2` SUBST_ALL_TAC >>
     drule_all sym_offset_inst_symbolic_run >>
     disch_then (qspecl_then [`own`, `env`, `allow_own`] strip_assume_tac) >>
     qexists `ss'` >> gvs[]) >>
  fs[]
QED

Theorem sym_non_bump_inst_symbolic_run_own:
  !allow_own own fuel ctx cp lo o2pc prog liveness dfg cfg fn inst next_liveness
   is_halting next_is_term bb_label base ps vs as ops ps' r ra rest mem0
   env ret srest labs0 ss.
    code_labels_agree prog lo /\ o2pc = build_offset_to_pc prog /\
    inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
    (inst.inst_opcode = CODESIZE ==> allow_own) /\
    (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
    source_memory_reads_disjoint cp inst vs /\
    context_source_memory_writes_disjoint cp inst vs /\
    opaque_use_ok fn /\ ~is_param_opcode inst.inst_opcode /\
    MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
    r.sr_spill_base <= ps'.ps_alloc.sa_spill_base /\
    ps'.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    generated_plan_state_wf_marked base ps /\ codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\ ~is_terminator inst.inst_opcode /\ inst_wf inst /\
    (inst.inst_opcode = LOG ==>
     ?tc args. inst.inst_operands = Lit tc :: args /\ w2n tc <= 4) /\
    (inst.inst_opcode = ASSERT ==> IS_SOME (FLOOKUP lo "revert")) /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      IS_SOME (stack_get_depth op ps.ps_stack) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
    (!lbl i. i < LENGTH (execute_plan cp.cp_initial_fmp ops) /\
             EL i (execute_plan cp.cp_initial_fmp ops) = AsmLabel lbl ==>
             ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
                   FLOOKUP o2pc off = SOME (as.as_pc + i)) /\
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op (frame_view fn ra vs) =
          operand_val (frame_view fn ra vs) lo op) /\
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\ operand_equiv dfg op at ==>
             operand_val (frame_view fn ra vs) lo op =
             operand_val (frame_view fn ra vs) lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T) inst.inst_outputs) /\
    (!dist prev val_op.
       inst.inst_opcode = PHI /\
       stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
         ps.ps_stack = SOME dist /\ vs.vs_prev_bb = SOME prev /\
       resolve_phi prev inst.inst_operands = SOME val_op ==>
       operand_val (frame_view fn ra vs) lo (stack_peek dist ps.ps_stack) =
         eval_operand val_op (frame_view fn ra vs)) /\
    EVERY (\s. case s of SOSpill off => off < dimword(:256)
      | SORestore off => off < dimword(:256) | _ => T) ops /\
    (!off. MEM (SORestore off) ops ==> off < dimword (:256)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps = SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp ops) /\
    dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok fn /\
    (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\
    (!dst x sz w off. inst.inst_opcode = CODECOPY /\
      inst.inst_operands = [dst; Var x; sz] /\ code_end_var fn x /\
      eval_operand (Var x) vs = SOME w /\ FLOOKUP lo "code_end" = SOME off ==>
      w2n (w - n2w off) < dimword (:256) DIV 2) /\
    sym_data_label prog env "code_end" /\
    (MEM (Label "runtime_begin") inst.inst_operands ==>
     sym_data_label prog env "runtime_begin") /\ asm_static_wf prog /\
    sym_frame_inv_own lo prog env own ctx cp fn ret srest labs0 ps as ss /\
    inst.inst_opcode <> BUMP ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' ==>
      ?ss'. sym_steps_mode allow_own prog env own
        (LENGTH (execute_plan cp.cp_initial_fmp ops) -
          (if inst.inst_opcode = ASSERT_UNREACHABLE then 1 else 0)) ss = SymOK ss' /\
        sym_kinds_ok cp fn ret srest ps' ss' /\
        (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
          FLOOKUP ss'.sym_mem_labels b = FLOOKUP labs0 b)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `MEM r cplan.cp_regions` >>
  rename1 `generated_plan_state_wf_marked sb ps` >>
  qpat_x_assum `o2pc = _` SUBST_ALL_TAC >>
  `asm_static_wf_tbl prog` by fs[asm_static_wf_iff_tbl] >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)` by
    (irule asmSymBridgeTheory.code_jump_map_ok_at_static_wf >>
     fs[fnPlanPlaceRevertPostambleTheory.code_labels_agree_def]) >>
  mp_tac (PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1,
    o2UnitShapeDefsTheory.fn_shape_ok_at_o1, codegenSymO2RelTheory.label_flow_own_ok_at_o1,
    GSYM sym_frame_inv_own_o1_def, AND_CLAUSES, REFL_CLAUSE,
    TypeBase.case_def_of ``:shape_level``]
    (Q.INST [`sh` |-> `ShapeO1`]
      (Q.SPECL [`allow_own`, `own`, `fuel`, `ctx`, `cplan`, `lo`, `build_offset_to_pc prog`,
        `prog`, `liveness`, `dfg`, `cfg`, `fn`, `inst`, `next_liveness`, `is_halting`,
        `next_is_term`, `bb_label`, `sb`, `ps`, `vs`, `as`, `ops`, `ps'`, `r`, `ra`, `rest`,
        `mem0`, `env`, `ret`, `srest`, `labs0`, `ss`] sym_non_bump_inst_symbolic_run_own_at))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
