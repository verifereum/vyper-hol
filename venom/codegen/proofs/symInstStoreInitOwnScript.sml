(* Fixed store, initial-FMP and BUMP instruction composition. *)
Theory symInstStoreInitOwn
Ancestors symInstPiecesFacts symInstPrefixOwn symInstPhiOwn symEmitOwn
  symEmitStoreOwn symEmitSim asmSymModeOwn symPostfixSim fnFrameDeepInst
  symPlannerSim stackPlanGen stackPlanOps stackModel asmSplice planExec
  codegenSymRel asmSymSem doSwapSim genBlockSim codegenSymO2Mode codegenSymStaticAt
  symShuffleSim

Theorem sym_istore_prepared_run_mode_core_at:
  inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst; value] /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  LIST_REL (\sv w. sval_conc slo sv = SOME w) localtop cs.as_stack /\
  sym_kinds_ok_at sh cplan fn ret [] ps (ss with sym_stack := localtop) /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\ ss.sym_stack = localtop ++ srest /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] ==>
  ?full. sym_steps_mode_at sh allow_own p env own 2 ss = SymOK full /\
    full.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest
      (release_dead_spills nl (ps with ps_stack := stack_pop 2 ps.ps_stack)) full
Proof
  strip_tac >>
  `?w off tail. localtop = Val w :: Val off :: tail /\
    (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n off) 32 b)` by
    (mp_tac (Q.INST [`ss` |-> `ss with sym_stack := localtop`, `srest` |-> `[]`, `vlo` |-> `lo`]
       sym_istore_prepared_safe_core_at) >> simp[] >>
     disch_then drule_all >> simp[]) >>
  `ss.sym_stack = Val w :: Val off :: (tail ++ srest)` by simp[] >>
  drule_all sym_istore_success_run >>
  disch_then (qspec_then `env` assume_tac) >>
  drule_then (qspecl_then [`sh`, `own`, `allow_own`] assume_tac)
    sym_steps_at_from_canonical >>
  goal_assum (drule_at Any) >> simp[] >> irule sym_kinds_ok_release_dead_spills_at >>
  irule sym_emit_kinds_pop_at >> qexistsl [`2`, `ps`, `ss`] >> simp[]
QED


val store_bridge_core_tm = let
  val (params, body) = strip_forall (concl asmSymBridgeTheory.asm_sym_rel_core_pc)
  val core = fst (dest_imp body)
  fun named n = case List.filter (fn v => fst (dest_var v) = n) (free_vars core) of
      [v] => v | _ => raise Fail ("missing bridge parameter " ^ n)
in list_mk_abs (params @ [named "cs", named "ss"], core) end;
val _ = Parse.temp_overload_on ("bridge_core", store_bridge_core_tm);

Theorem sym_initial_fmp_generated_cleanup_mode_core_at:
  (!n cs ss ss'. B cs ss /\ sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc p n cs = AsmOK cs' /\ B cs' ss') /\
  inst.inst_opcode = INITIAL_FMP /\ inst.inst_operands = [Lit bound] /\ inst.inst_outputs = [x] /\
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  emitted = ps with ps_stack := stack_push (Var x) ps.ps_stack /\
  spill_alloc_layout_wf emitted.ps_alloc emitted.ps_spilled /\
  (if halt then ([],emitted)
   else popmany_plan (if MEM x nl then [] else [Var x]) emitted) = (pops,ps8) /\
  (if MEM x nl then optimistic_swap_plan dfg inst nl term ps8 else ([],ps8)) = (opts,ps9) /\
  qs = release_dead_spills nl ps9 /\
  (!off. MEM (SOSpill off) (pops ++ opts) ==> off < dimword (:256)) /\
  (!off b. MEM (SOSpill off) (pops ++ opts) /\ in_mem_range off 32 b ==>
    R b /\ context_spill_byte cplan b) /\
  B cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  asm_block_at p ss.sym_base.as_pc
    (execute_plan initial_fmp ([SOInitialFmp (w2n bound)] ++ (pops ++ opts))) ==>
  ?final. sym_steps_mode_at sh allow_own p env own
      (LENGTH (execute_plan initial_fmp ([SOInitialFmp (w2n bound)] ++ (pops ++ opts)))) ss = SymOK final /\
    sym_kinds_ok_at sh cplan fn ret srest qs final /\
    (!b. ~R b ==> FLOOKUP final.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `v = initial_fmp_value initial_fmp (w2n bound)` >>
  `execute_plan initial_fmp ([SOInitialFmp (w2n bound)] ++ (pops ++ opts)) =
   [AsmPush (encode_num_bytes v)] ++ execute_plan initial_fmp (pops ++ opts)` by
    (CONV_TAC (LAND_CONV (REWR_CONV stackOpSimTheory.execute_plan_append)) >>
     simp[planExecTheory.execute_plan_singleton, planExecTheory.exec_stack_op_def, Abbr `v`]) >>
  `asm_block_at p ss.sym_base.as_pc [AsmPush (encode_num_bytes v)] /\
   asm_block_at p (ss.sym_base.as_pc + 1) (execute_plan initial_fmp (pops ++ opts))` by
    fs[stackOpSimTheory.asm_block_at_cons] >>
  qabbrev_tac `mid = ss with <|sym_base := asm_next (ss.sym_base with as_stack := []);
    sym_stack := Val (n2w v) :: ss.sym_stack|>` >>
  `sym_steps_mode_at sh allow_own p env own 1 ss = SymOK mid` by
    (`sym_steps p env 1 ss = SymOK mid`
       by (simp[Abbr `mid`] >> irule sym_initial_fmp_run >> simp[]) >>
     drule_then (qspecl_then [`sh`, `own`, `allow_own`] ACCEPT_TAC)
       sym_steps_at_from_canonical) >>
  `mid.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
   mid.sym_mem_labels = ss.sym_mem_labels` by simp[Abbr `mid`, asmSemTheory.asm_next_def] >>
  `op_kind_ok_at sh fn ret (Var x) (Val (n2w v))` by
    (irule symInstKindsTheory.ordinary_output_kind_at >> simp[] >>
     qexists `inst` >> Cases_on `sh` >> simp[ptr_output_inst_at_def]) >>
  `sym_kinds_ok_at sh cplan fn ret srest emitted mid` by
    (qpat_x_assum `sym_kinds_ok_at sh _ _ _ _ ps ss` mp_tac >>
     simp[sym_kinds_ok_at_def, Abbr `mid`, stack_push_def, listTheory.REVERSE_SNOC] >>
     strip_tac >> rename1 `LIST_REL _ _ top` >> qexists `Val (n2w v) :: top` >> simp[]) >>
  `LENGTH inst.inst_outputs <= 1 /\
   (!out. inst.inst_outputs = [out] ==> stack_get_depth (Var out) emitted.ps_stack = SOME 0)` by
    simp[stack_get_depth_def, stack_push_def, listTheory.REVERSE_SNOC, stack_find_def] >>
  `(if inst.inst_outputs = [] \/ halt then ([],emitted)
    else popmany_plan (MAP Var (FILTER (\out. ~MEM out nl) inst.inst_outputs)) emitted) = (pops,ps8) /\
   (if FILTER (\out. MEM out nl) inst.inst_outputs = [] then ([],ps8)
    else optimistic_swap_plan dfg inst nl term ps8) = (opts,ps9)` by
    (Cases_on `MEM x nl` >> gvs[]) >>
  `asm_block_at p mid.sym_base.as_pc (execute_plan initial_fmp (pops ++ opts))` by simp[] >>
  drule_all (Q.INST [`inst` |-> `inst`, `is_halting` |-> `halt`, `next_term` |-> `term`]
    sym_regular_generated_postfix_sim_marked_at) >>
  disch_then (qspec_then `env` strip_assume_tac) >>
  rename1 `sym_steps p env (LENGTH (execute_plan initial_fmp (pops ++ opts))) mid = SymOK final` >>
  drule_then (qspecl_then [`sh`, `own`, `allow_own`] assume_tac)
    sym_steps_at_from_canonical >>
  qexists `final` >> simp[] >>
  `sym_steps_mode_at sh allow_own p env own
    (1 + LENGTH (execute_plan initial_fmp (pops ++ opts))) ss = SymOK final`
    suffices_by simp[arithmeticTheory.ADD1] >>
  pure_once_rewrite_tac[sym_steps_mode_at_add] >> simp[]
QED

Theorem sym_initial_fmp_generated_cleanup_own_at:
  inst.inst_opcode = INITIAL_FMP /\ inst.inst_operands = [Lit bound] /\ inst.inst_outputs = [x] /\
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  emitted = ps with ps_stack := stack_push (Var x) ps.ps_stack /\
  spill_alloc_layout_wf emitted.ps_alloc emitted.ps_spilled /\
  (if halt then ([],emitted)
   else popmany_plan (if MEM x nl then [] else [Var x]) emitted) = (pops,ps8) /\
  (if MEM x nl then optimistic_swap_plan dfg inst nl term ps8 else ([],ps8)) = (opts,ps9) /\
  qs = release_dead_spills nl ps9 /\
  (!off. MEM (SOSpill off) (pops ++ opts) ==> off < dimword (:256)) /\
  (!off b. MEM (SOSpill off) (pops ++ opts) /\ in_mem_range off 32 b ==>
    R b /\ context_spill_byte cplan b) /\
  asm_static_wf_tbl p /\ code_jump_map_ok p lo o2pc /\ asm_sym_rel_own_at sh lo p env own cs ss /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  asm_block_at p ss.sym_base.as_pc
    (execute_plan initial_fmp ([SOInitialFmp (w2n bound)] ++ (pops ++ opts))) ==>
  ?final. sym_steps_mode_at sh allow_own p env own
      (LENGTH (execute_plan initial_fmp ([SOInitialFmp (w2n bound)] ++ (pops ++ opts)))) ss = SymOK final /\
    sym_kinds_ok_at sh cplan fn ret srest qs final /\
    (!b. ~R b ==> FLOOKUP final.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  strip_tac >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'` by metis_tac[asm_sym_steps_mode_sim_at] >>
  drule_all (Q.INST [`B` |-> `asm_sym_rel_own_at sh lo p env own`]
    sym_initial_fmp_generated_cleanup_mode_core_at) >> simp[]
QED

Theorem sym_initial_fmp_generated_cleanup_own:
  inst.inst_opcode = INITIAL_FMP /\ inst.inst_operands = [Lit bound] /\ inst.inst_outputs = [x] /\
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  emitted = ps with ps_stack := stack_push (Var x) ps.ps_stack /\
  spill_alloc_layout_wf emitted.ps_alloc emitted.ps_spilled /\
  (if halt then ([],emitted)
   else popmany_plan (if MEM x nl then [] else [Var x]) emitted) = (pops,ps8) /\
  (if MEM x nl then optimistic_swap_plan dfg inst nl term ps8 else ([],ps8)) = (opts,ps9) /\
  qs = release_dead_spills nl ps9 /\
  (!off. MEM (SOSpill off) (pops ++ opts) ==> off < dimword (:256)) /\
  (!off b. MEM (SOSpill off) (pops ++ opts) /\ in_mem_range off 32 b ==>
    R b /\ context_spill_byte cplan b) /\
  asm_static_wf p /\ code_labels_agree p lo /\ asm_sym_rel_own lo p env own cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  asm_block_at p ss.sym_base.as_pc
    (execute_plan initial_fmp ([SOInitialFmp (w2n bound)] ++ (pops ++ opts))) ==>
  ?final. sym_steps_mode allow_own p env own
      (LENGTH (execute_plan initial_fmp ([SOInitialFmp (w2n bound)] ++ (pops ++ opts)))) ss = SymOK final /\
    sym_kinds_ok cplan fn ret srest qs final /\
    (!b. ~R b ==> FLOOKUP final.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_static_wf_tbl p` by fs[asm_static_wf_iff_tbl] >>
  `code_jump_map_ok p lo (build_offset_to_pc p)` by
    (irule asmSymBridgeTheory.code_jump_map_ok_at_static_wf >>
     fs[fnPlanPlaceRevertPostambleTheory.code_labels_agree_def]) >>
  mp_tac (PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1, asm_sym_rel_own_at_o1,
    o2UnitShapeDefsTheory.fn_shape_ok_at_o1, codegenSymO2RelTheory.label_flow_own_ok_at_o1,
    GSYM sym_frame_inv_own_o1_def, REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`] sym_initial_fmp_generated_cleanup_own_at)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem sym_initial_fmp_inst_symbolic_run_mode_core_at:
  (!n cs ss ss'. B cs ss /\ sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc prog n cs = AsmOK cs' /\ B cs' ss') /\
  inst.inst_opcode = INITIAL_FMP /\ inst.inst_operands = [] /\ inst.inst_outputs = [x] /\
  generated_plan_state_wf_marked sb ps /\ codegen_ready_fn fn /\ MEM inst (fn_insts fn) /\
  EVERY (\op. EVERY (\out. case op of Var v => v <> out | _ => T)
    inst.inst_outputs) ps.ps_stack /\
  (!op. op IN FDOM ps.ps_spilled ==>
    EVERY (\out. case op of Var v => v <> out | _ => T) inst.inst_outputs) /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= qs.ps_alloc.sa_spill_base /\ qs.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  generate_inst_plan liveness dfg cfg fn inst nl halt term bb ps = SOME (ops,qs) /\
  asm_block_at prog cs.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  B cs ss /\ ss.sym_base.as_pc = cs.as_pc /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
    FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b) ==>
  ?final. sym_steps_mode_at sh allow_own prog env own (LENGTH (execute_plan cplan.cp_initial_fmp ops)) ss = SymOK final /\
    sym_kinds_ok_at sh cplan fn ret srest qs final /\
    (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
      FLOOKUP final.sym_mem_labels b = FLOOKUP labs0 b)
Proof
  strip_tac >>
  qpat_x_assum `MEM inst (fn_insts fn)`
    (mp_tac o MATCH_MP venomFnInstsProofsTheory.fn_insts_mem_block) >>
  strip_tac >>
  `inst_wf inst` by
    (qpat_x_assum `codegen_ready_fn fn` mp_tac >>
     simp[codegen_ready_fn_def, venomWfTheory.fn_inst_wf_def] >>
     metis_tac[]) >>
  qpat_x_assum `inst_wf inst` mp_tac >>
  simp[venomWfTheory.inst_wf_def]
QED

Theorem sym_initial_fmp_inst_symbolic_run_own_at:
  inst.inst_opcode = INITIAL_FMP /\ inst.inst_operands = [] /\ inst.inst_outputs = [x] /\
  generated_plan_state_wf_marked sb ps /\ codegen_ready_fn fn /\ MEM inst (fn_insts fn) /\
  EVERY (\op. EVERY (\out. case op of Var v => v <> out | _ => T)
    inst.inst_outputs) ps.ps_stack /\
  (!op. op IN FDOM ps.ps_spilled ==>
    EVERY (\out. case op of Var v => v <> out | _ => T) inst.inst_outputs) /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= qs.ps_alloc.sa_spill_base /\ qs.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  generate_inst_plan liveness dfg cfg fn inst nl halt term bb ps = SOME (ops,qs) /\
  asm_static_wf_tbl prog /\ code_jump_map_ok prog lo o2pc /\
  asm_block_at prog cs.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  sym_frame_inv_own_at sh lo prog env own ctx cplan fn ret srest labs0 ps cs ss ==>
  ?final. sym_steps_mode_at sh allow_own prog env own (LENGTH (execute_plan cplan.cp_initial_fmp ops)) ss = SymOK final /\
    sym_kinds_ok_at sh cplan fn ret srest qs final /\
    (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
      FLOOKUP final.sym_mem_labels b = FLOOKUP labs0 b)
Proof
  strip_tac >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo prog env own cs ss /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc prog n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo prog env own cs' ss'` by metis_tac[asm_sym_steps_mode_sim_at] >>
  `asm_sym_rel_own_at sh lo prog env own cs ss /\ ss.sym_base.as_pc = cs.as_pc /\
   sym_kinds_ok_at sh cplan fn ret srest ps ss /\
   (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
     FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b)` by
    (Cases_on `sh` >> fs[sym_frame_inv_own_at_def, asm_sym_rel_own_at_def] >>
     metis_tac[asmSymForwardOwnTheory.asm_sym_rel_own_pc]) >>
  drule_all (Q.INST [`B` |-> `asm_sym_rel_own_at sh lo prog env own`]
    sym_initial_fmp_inst_symbolic_run_mode_core_at) >> simp[]
QED

Theorem sym_initial_fmp_inst_symbolic_run_own:
  inst.inst_opcode = INITIAL_FMP /\ inst.inst_operands = [] /\ inst.inst_outputs = [x] /\
  generated_plan_state_wf_marked sb ps /\ codegen_ready_fn fn /\ MEM inst (fn_insts fn) /\
  EVERY (\op. EVERY (\out. case op of Var v => v <> out | _ => T)
    inst.inst_outputs) ps.ps_stack /\
  (!op. op IN FDOM ps.ps_spilled ==>
    EVERY (\out. case op of Var v => v <> out | _ => T) inst.inst_outputs) /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= qs.ps_alloc.sa_spill_base /\ qs.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  generate_inst_plan liveness dfg cfg fn inst nl halt term bb ps = SOME (ops,qs) /\
  asm_static_wf prog /\ code_labels_agree prog lo /\
  asm_block_at prog cs.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  sym_frame_inv_own lo prog env own ctx cplan fn ret srest labs0 ps cs ss ==>
  ?final. sym_steps_mode allow_own prog env own (LENGTH (execute_plan cplan.cp_initial_fmp ops)) ss = SymOK final /\
    sym_kinds_ok cplan fn ret srest qs final /\
    (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
      FLOOKUP final.sym_mem_labels b = FLOOKUP labs0 b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_static_wf_tbl prog` by fs[asm_static_wf_iff_tbl] >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)` by
    (irule asmSymBridgeTheory.code_jump_map_ok_at_static_wf >>
     fs[fnPlanPlaceRevertPostambleTheory.code_labels_agree_def]) >>
  mp_tac (PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1, asm_sym_rel_own_at_o1,
    o2UnitShapeDefsTheory.fn_shape_ok_at_o1, codegenSymO2RelTheory.label_flow_own_ok_at_o1,
    GSYM sym_frame_inv_own_o1_def, REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`] sym_initial_fmp_inst_symbolic_run_own_at)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem sym_istore_inst_symbolic_run_mode_core_at:
  (!n cs ss ss'. bridge_core lo code_ok cs ss /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc prog n cs = AsmOK cs' /\
      bridge_core lo code_ok cs' ss') /\
  inst.inst_opcode = ISTORE /\ inst_wf inst /\ inst.inst_operands = [dst; value] /\
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs /\
  opaque_use_ok fn /\ ~is_param_opcode inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= qs.ps_alloc.sa_spill_base /\ qs.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked sb ps /\ codegen_ready_fn fn /\ MEM inst (fn_insts fn) /\
  LENGTH [dst; value] <= LENGTH (SND (emit_input_plan ISTORE [dst; value] nl ps)).ps_stack /\
  (!op. MEM op [dst; value] /\ is_var_operand op ==> MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled) /\
  (!l. MEM (Label l) [dst; value] ==> IS_SOME (FLOOKUP lo l)) /\
  (!op. MEM op [dst; value] ==> eval_operand op (frame_view fn ra vs) =
    operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op [dst; value] /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at [dst; value]) /\
    operand_equiv dfg op at ==> operand_val (frame_view fn ra vs) lo op =
      operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) [dst; value] /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs cs /\
  generate_inst_plan liveness dfg cfg fn inst nl halt term bb ps = SOME (ops,qs) /\
  asm_block_at prog cs.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ asm_static_wf_tbl prog /\
  bridge_core lo code_ok cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
    FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b) /\
  (fn_has_retpc fn ==> MEM (AsmLabel ret) prog) /\
  step_inst fuel ctx inst vs = OK vsout ==>
  ?final. sym_steps_mode_at sh allow_own prog env own (LENGTH (execute_plan cplan.cp_initial_fmp ops)) ss = SymOK final /\
    sym_kinds_ok_at sh cplan fn ret srest qs final /\
    (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
      FLOOKUP final.sym_mem_labels b = FLOOKUP labs0 b)
Proof
  strip_tac >> drule_all istore_plan_decompose >> strip_tac >>
  rename1 `emit_input_plan ISTORE [dst; value] nl ps = (iops,prepared)` >>
  rename1 `reorder_plan _ [dst; value] prepared = (rops,arranged)` >>
  `r.sr_spill_base <= ps.ps_alloc.sa_spill_base /\
   arranged.ps_alloc.sa_next_offset <= r.sr_spill_end` by
    (gvs[allocMonoTheory.release_dead_spills_spill_base,
      allocMonoTheory.release_dead_spills_next_offset] >>
     metis_tac[allocMonoTheory.emit_input_plan_spill_base,
       allocMonoTheory.reorder_plan_spill_base]) >>
  `EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) (iops ++ rops) /\
   asm_block_at prog cs.as_pc (execute_plan cplan.cp_initial_fmp (iops ++ rops))` by
    gvs[listTheory.EVERY_APPEND, stackOpSimTheory.execute_plan_append,
      stackOpSimTheory.asm_block_at_append] >>
  `emit_input_plan inst.inst_opcode [dst; value] nl ps = (iops,prepared)` by simp[] >>
  drule (CONV_RULE (REWR_CONV (GSYM AND_IMP_INTRO))
    (Q.INST [`initial_fmp` |-> `cplan.cp_initial_fmp`, `labs0` |-> `labs0`]
      (SPEC_ALL sym_frame_selected_prefix_paired_mode_conditional_at))) >>
  disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
  disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `sym_kinds_ok_at sh _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `asm_block_at _ _ (execute_plan _ (iops ++ rops))`)) >>
  simp[] >> disch_then (qspecl_then [`sb`, `r`, `labs0`, `qs`] mp_tac) >>
  (impl_tac >-
    (simp[] >> conj_tac
     >- (conj_tac >- (qexists `m` >> simp[]) >>
         rpt strip_tac >>
         qpat_x_assum `!i l d j. FLOOKUP ss.sym_mem_labels i = _ ==> _`
           (qspecl_then [`i`, `l`, `d`, `j`] mp_tac) >> simp[]) >>
     conj_tac >- (qpat_x_assum `LENGTH [dst; value] <= _` mp_tac >> simp[]) >>
     qpat_x_assum `!op at. _ /\ _ /\ operand_equiv dfg op at ==> _` mp_tac >> simp[])) >> strip_tac >>
  `asm_block_at prog ready.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"]` by
    gvs[stackOpSimTheory.execute_plan_append, planExecTheory.execute_plan_def,
      planExecTheory.exec_stack_op_def, stackOpSimTheory.asm_block_at_append] >>
  drule_at (Pat `venom_asm_rel _ arranged _ mid`)
    (Q.INST [`own` |-> `own`, `env` |-> `env`, `nl` |-> `nl`, `allow_own` |-> `allow_own`]
      (SPEC_ALL sym_istore_prepared_run_mode_core_at)) >>
  disch_then (drule_at (Pat `sym_kinds_ok_at sh _ _ _ [] _ _`)) >>
  disch_then (drule_at (Pat `sym_kinds_ok_at sh _ _ _ _ _ ready`)) >>
  disch_then (drule_at (Pat `inst.inst_opcode = ISTORE`)) >>
  disch_then (drule_at (Pat `asm_block_at _ ready.sym_base.as_pc _`)) >>
  disch_then (drule_at (Pat `LIST_REL _ localtop mid.as_stack`)) >>
  disch_then (drule_at (Pat `MEM fn ctx.ctx_functions`)) >>
  simp[] >> disch_then (qspec_then `stack_pop 2 arranged.ps_stack` mp_tac) >>
  disch_then (qspecl_then [`own`, `nl`, `env`, `allow_own`] mp_tac) >>
  (impl_tac >-
    (simp[venomMemPropsTheory.eval_operand_with_memory,
      genFrameSimTheory.operand_val_memory_update] >>
     rpt conj_tac
     >- (qpat_x_assum `EVERY _ [dst; value]` mp_tac >> simp[] >> rpt strip_tac >> simp[])
     >- (qpat_x_assum `EVERY _ [dst; value]` mp_tac >> simp[] >> rpt strip_tac >> simp[]) >>
     qpat_x_assum `!op. MEM op [dst; value] ==> _` mp_tac >> simp[])) >> strip_tac >>
  qexists `full` >> conj_tac
  >- (`sym_steps_mode_at sh allow_own prog env own
        (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) + 2) ss = SymOK full`
       suffices_by
       simp[stackOpSimTheory.execute_plan_append, planExecTheory.execute_plan_def,
         planExecTheory.exec_stack_op_def] >>
      simp[Once sym_steps_mode_at_add]) >>
  conj_tac >-
    (qpat_x_assum `qs = _` (fn th => pure_rewrite_tac [th]) >>
     qpat_x_assum `sym_kinds_ok_at sh _ _ _ _ _ full` mp_tac >>
     qpat_x_assum `arranged.ps_stack = _` (fn th => pure_once_rewrite_tac [GSYM th]) >>
     simp[NoAsms]) >>
  rpt strip_tac >>
  `FLOOKUP full.sym_mem_labels b = FLOOKUP ready.sym_mem_labels b` by simp[] >>
  `FLOOKUP ready.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b` by simp[] >>
  `FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b` by simp[] >> simp[]
QED

Theorem sym_istore_inst_symbolic_run_own_at:
  inst.inst_opcode = ISTORE /\ inst_wf inst /\ inst.inst_operands = [dst; value] /\
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs /\
  opaque_use_ok fn /\ ~is_param_opcode inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= qs.ps_alloc.sa_spill_base /\ qs.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked sb ps /\ codegen_ready_fn fn /\ MEM inst (fn_insts fn) /\
  LENGTH [dst; value] <= LENGTH (SND (emit_input_plan ISTORE [dst; value] nl ps)).ps_stack /\
  (!op. MEM op [dst; value] /\ is_var_operand op ==> MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled) /\
  (!l. MEM (Label l) [dst; value] ==> IS_SOME (FLOOKUP lo l)) /\
  (!op. MEM op [dst; value] ==> eval_operand op (frame_view fn ra vs) =
    operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op [dst; value] /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at [dst; value]) /\
    operand_equiv dfg op at ==> operand_val (frame_view fn ra vs) lo op =
      operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) [dst; value] /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs cs /\
  generate_inst_plan liveness dfg cfg fn inst nl halt term bb ps = SOME (ops,qs) /\
  asm_block_at prog cs.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ asm_static_wf_tbl prog /\
  code_jump_map_ok prog lo o2pc /\
  sym_frame_inv_own_at sh lo prog env own ctx cplan fn ret srest labs0 ps cs ss /\
  step_inst fuel ctx inst vs = OK vsout ==>
  ?final. sym_steps_mode_at sh allow_own prog env own (LENGTH (execute_plan cplan.cp_initial_fmp ops)) ss = SymOK final /\
    sym_kinds_ok_at sh cplan fn ret srest qs final /\
    (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
      FLOOKUP final.sym_mem_labels b = FLOOKUP labs0 b)
Proof
  strip_tac >>
  `!n cs ss ss'. bridge_core lo
      (\code. asm_data_env_lo_ok lo prog env own /\ code = own /\ (sh = ShapeO2 ==> sym_table_lo_ok lo prog env)) cs ss /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc prog n cs = AsmOK cs' /\
      bridge_core lo (\code. asm_data_env_lo_ok lo prog env own /\ code = own /\ (sh = ShapeO2 ==> sym_table_lo_ok lo prog env)) cs' ss'` by
    (simp[asm_sym_rel_core_own_at] >> metis_tac[asm_sym_steps_mode_sim_at]) >>
  `bridge_core lo (\code. asm_data_env_lo_ok lo prog env own /\ code = own /\ (sh = ShapeO2 ==> sym_table_lo_ok lo prog env)) cs ss /\
   sym_kinds_ok_at sh cplan fn ret srest ps ss /\
   (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
     FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b) /\
   (fn_has_retpc fn ==> MEM (AsmLabel ret) prog)` by
    fs[asm_sym_rel_core_own_at, sym_frame_inv_own_at_def] >>
  drule (CONV_RULE (REWR_CONV (GSYM AND_IMP_INTRO))
    (SPEC_ALL sym_istore_inst_symbolic_run_mode_core_at)) >>
  disch_then (drule_at (Pat `step_inst _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `sym_kinds_ok_at sh _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `generated_plan_state_wf_marked _ _`)) >>
  disch_then (drule_at (Pat `MEM r cplan.cp_regions`)) >>
  disch_then (qspecl_then [`value`, `labs0`, `dst`] mp_tac) >>
  (impl_tac >-
    (simp[] >> conj_tac
     >- (qpat_x_assum `!op at. _ /\ _ /\ operand_equiv dfg op at ==> _` mp_tac >> simp[]) >>
     conj_tac >- (qexists `m` >> simp[]) >>
     rpt strip_tac >>
     qpat_x_assum `!i l d j. FLOOKUP ss.sym_mem_labels i = _ ==> _`
       (qspecl_then [`i`, `l`, `d`, `j`] mp_tac) >> simp[])) >> simp[]
QED

Theorem sym_istore_inst_symbolic_run_own:
  inst.inst_opcode = ISTORE /\ inst_wf inst /\ inst.inst_operands = [dst; value] /\
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs /\
  opaque_use_ok fn /\ ~is_param_opcode inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= qs.ps_alloc.sa_spill_base /\ qs.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked sb ps /\ codegen_ready_fn fn /\ MEM inst (fn_insts fn) /\
  LENGTH [dst; value] <= LENGTH (SND (emit_input_plan ISTORE [dst; value] nl ps)).ps_stack /\
  (!op. MEM op [dst; value] /\ is_var_operand op ==> MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled) /\
  (!l. MEM (Label l) [dst; value] ==> IS_SOME (FLOOKUP lo l)) /\
  (!op. MEM op [dst; value] ==> eval_operand op (frame_view fn ra vs) =
    operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op [dst; value] /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at [dst; value]) /\
    operand_equiv dfg op at ==> operand_val (frame_view fn ra vs) lo op =
      operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) [dst; value] /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs cs /\
  generate_inst_plan liveness dfg cfg fn inst nl halt term bb ps = SOME (ops,qs) /\
  asm_block_at prog cs.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ asm_static_wf prog /\
  code_labels_agree prog lo /\
  sym_frame_inv_own lo prog env own ctx cplan fn ret srest labs0 ps cs ss /\
  step_inst fuel ctx inst vs = OK vsout ==>
  ?final. sym_steps_mode allow_own prog env own (LENGTH (execute_plan cplan.cp_initial_fmp ops)) ss = SymOK final /\
    sym_kinds_ok cplan fn ret srest qs final /\
    (!b. context_spill_byte cplan b /\ ~closure_spill_byte ctx cplan fn.fn_name b ==>
      FLOOKUP final.sym_mem_labels b = FLOOKUP labs0 b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_static_wf_tbl prog` by fs[asm_static_wf_iff_tbl] >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)` by
    (irule asmSymBridgeTheory.code_jump_map_ok_at_static_wf >>
     fs[fnPlanPlaceRevertPostambleTheory.code_labels_agree_def]) >>
  mp_tac (PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1, asm_sym_rel_own_at_o1,
    o2UnitShapeDefsTheory.fn_shape_ok_at_o1, codegenSymO2RelTheory.label_flow_own_ok_at_o1,
    GSYM sym_frame_inv_own_o1_def, REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc prog`] sym_istore_inst_symbolic_run_own_at)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem sym_istore_prepared_run_own_at:
  inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst; value] /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_sym_rel_own_at sh lo p env own cs (ss with sym_stack := localtop) /\
  sym_kinds_ok_at sh cplan fn ret [] ps (ss with sym_stack := localtop) /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\ ss.sym_stack = localtop ++ srest /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] ==>
  ?full. sym_steps_mode_at sh allow_own p env own 2 ss = SymOK full /\
    full.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest
      (release_dead_spills nl (ps with ps_stack := stack_pop 2 ps.ps_stack)) full
Proof
  strip_tac >>
  `LIST_REL (\sv w. sval_conc lo sv = SOME w) localtop cs.as_stack` by
    (Cases_on `sh` >> fs[asm_sym_rel_own_at_def, asmSymBridgeTheory.asm_sym_rel_own_def]) >>
  drule_all sym_istore_prepared_run_mode_core_at >> simp[]
QED

Theorem sym_istore_prepared_run_own =
  PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1, asm_sym_rel_own_at_o1,
    o2UnitShapeDefsTheory.fn_shape_ok_at_o1, codegenSymO2RelTheory.label_flow_own_ok_at_o1,
    REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`sh` |-> `ShapeO1`] sym_istore_prepared_run_own_at)

Theorem sym_bump_prepared_local_emit_mode_core_at:
  (!cs ss. R cs ss ==> ss.sym_base.as_pc = cs.as_pc) /\
  (!n cs ss ss'. R cs ss /\ sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc p n cs = AsmOK cs' /\ R cs' ss') /\
  inst.inst_opcode = BUMP /\ inst.inst_operands = [base_op; size_op] /\
  inst.inst_outputs = [ptr; next] /\ ptr <> next /\
  ssa_form fn /\ opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  R cs ss /\ sym_kinds_ok_at sh cplan fn ret [] ps ss /\
  venom_asm_rel lo ps vs cs /\ ps.ps_stack = residual ++ [base_op; size_op] /\
  base_op <> dead_stack_marker /\ size_op <> dead_stack_marker /\
  operand_val vs lo base_op = SOME base_val /\ operand_val vs lo size_op = SOME sz /\
  EVERY (\op. case op of Var x => x <> ptr /\ x <> next | _ => T) ps.ps_stack /\
  (!op. op IN FDOM ps.ps_spilled ==>
    case op of Var x => x <> ptr /\ x <> next | _ => T) /\
  qs = ps with ps_stack := stack_push (Var next)
    (stack_push (Var ptr) (stack_pop 2 ps.ps_stack)) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "DUP2"; AsmOp "ADD"] ==>
  ?cs' ss'. asm_steps lo o2pc p 2 cs = AsmOK cs' /\
    venom_asm_rel lo qs (update_var next (base_val + sz) (update_var ptr base_val vs)) cs' /\
    cs'.as_pc = cs.as_pc + 2 /\
    sym_steps_mode_at sh allow_own p env own 2 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\ sym_kinds_ok_at sh cplan fn ret [] qs ss' /\
    qs.ps_stack = residual ++ [Var ptr; Var next]
Proof
  strip_tac >>
  `asm_block_at p cs.as_pc (execute_plan 0 bump_emit_ops)` by
    (gvs[stackPlanGenTheory.bump_emit_ops_def, planExecTheory.execute_plan_def,
      planExecTheory.exec_stack_op_def, planExecTheory.dup_name_def] >> metis_tac[]) >>
  drule_at (Pat `venom_asm_rel _ _ _ _`) emitSimTheory.bump_emit_sim >>
  disch_then (drule_at (Pat `asm_block_at _ _ _`)) >>
  simp[] >> disch_then (qspecl_then [`o2pc`, `ptr`, `next`] mp_tac) >>
  (impl_tac >- gvs[]) >> strip_tac >>
  drule_at (Pat `asm_steps _ _ _ _ _ = _`) sym_bump_source_emit_mode_conditional_at >>
  disch_then (drule_at (Pat `sym_kinds_ok_at sh _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `R cs ss`)) >>
  disch_then (drule_at (Pat `MEM inst (fn_insts fn)`)) >>
  simp[] >> disch_then (qspecl_then [`own`, `env`, `ctx`, `allow_own`] mp_tac) >>
  simp[] >> (impl_tac >- metis_tac[]) >> strip_tac >>
  goal_assum (drule_at Any) >>
  simp[stackModelTheory.stack_push_def, stackModelTheory.stack_pop_def,
    listTheory.SNOC_APPEND, rich_listTheory.BUTLASTN_APPEND2, listTheory.TAKE_APPEND1]
QED

Theorem sym_bump_prepared_local_emit_own_at:
  inst.inst_opcode = BUMP /\ inst.inst_operands = [base_op; size_op] /\
  inst.inst_outputs = [ptr; next] /\ ptr <> next /\
  ssa_form fn /\ opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ fn_shape_ok_at sh fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_static_wf_tbl p /\ code_jump_map_ok p lo o2pc /\ asm_sym_rel_own_at sh lo p env own cs ss /\
  sym_kinds_ok_at sh cplan fn ret [] ps ss /\
  venom_asm_rel lo ps vs cs /\ ps.ps_stack = residual ++ [base_op; size_op] /\
  base_op <> dead_stack_marker /\ size_op <> dead_stack_marker /\
  operand_val vs lo base_op = SOME base_val /\ operand_val vs lo size_op = SOME sz /\
  EVERY (\op. case op of Var x => x <> ptr /\ x <> next | _ => T) ps.ps_stack /\
  (!op. op IN FDOM ps.ps_spilled ==>
    case op of Var x => x <> ptr /\ x <> next | _ => T) /\
  qs = ps with ps_stack := stack_push (Var next)
    (stack_push (Var ptr) (stack_pop 2 ps.ps_stack)) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "DUP2"; AsmOp "ADD"] ==>
  ?cs' ss'. asm_steps lo o2pc p 2 cs = AsmOK cs' /\
    venom_asm_rel lo qs (update_var next (base_val + sz) (update_var ptr base_val vs)) cs' /\
    cs'.as_pc = cs.as_pc + 2 /\
    sym_steps_mode_at sh allow_own p env own 2 ss = SymOK ss' /\
    asm_sym_rel_own_at sh lo p env own cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\ sym_kinds_ok_at sh cplan fn ret [] qs ss' /\
    qs.ps_stack = residual ++ [Var ptr; Var next]
Proof
  strip_tac >> irule sym_bump_prepared_local_emit_mode_core_at >>
  simp[] >> rpt conj_tac
  >- (Cases_on `sh` >> fs[asm_sym_rel_own_at_def] >>
      metis_tac[asmSymForwardOwnTheory.asm_sym_rel_own_pc])
  >- metis_tac[asm_sym_steps_mode_sim_at]
  >- metis_tac[] >>
  qexistsl [`base_op`, `inst`, `ps`, `size_op`] >> simp[]
QED
Theorem sym_bump_prepared_local_emit_own:
  inst.inst_opcode = BUMP /\ inst.inst_operands = [base_op; size_op] /\
  inst.inst_outputs = [ptr; next] /\ ptr <> next /\
  ssa_form fn /\ opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_static_wf p /\ code_labels_agree p lo /\ asm_sym_rel_own lo p env own cs ss /\
  sym_kinds_ok cplan fn ret [] ps ss /\
  venom_asm_rel lo ps vs cs /\ ps.ps_stack = residual ++ [base_op; size_op] /\
  base_op <> dead_stack_marker /\ size_op <> dead_stack_marker /\
  operand_val vs lo base_op = SOME base_val /\ operand_val vs lo size_op = SOME sz /\
  EVERY (\op. case op of Var x => x <> ptr /\ x <> next | _ => T) ps.ps_stack /\
  (!op. op IN FDOM ps.ps_spilled ==>
    case op of Var x => x <> ptr /\ x <> next | _ => T) /\
  qs = ps with ps_stack := stack_push (Var next)
    (stack_push (Var ptr) (stack_pop 2 ps.ps_stack)) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "DUP2"; AsmOp "ADD"] ==>
  ?cs' ss'. asm_steps lo (build_offset_to_pc p) p 2 cs = AsmOK cs' /\
    venom_asm_rel lo qs (update_var next (base_val + sz) (update_var ptr base_val vs)) cs' /\
    cs'.as_pc = cs.as_pc + 2 /\
    sym_steps_mode allow_own p env own 2 ss = SymOK ss' /\
    asm_sym_rel_own lo p env own cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\ sym_kinds_ok cplan fn ret [] qs ss' /\
    qs.ps_stack = residual ++ [Var ptr; Var next]
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_static_wf_tbl p` by fs[asm_static_wf_iff_tbl] >>
  `code_jump_map_ok p lo (build_offset_to_pc p)` by
    (irule asmSymBridgeTheory.code_jump_map_ok_at_static_wf >>
     fs[fnPlanPlaceRevertPostambleTheory.code_labels_agree_def]) >>
  mp_tac (PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1, asm_sym_rel_own_at_o1,
    o2UnitShapeDefsTheory.fn_shape_ok_at_o1, codegenSymO2RelTheory.label_flow_own_ok_at_o1,
    GSYM sym_frame_inv_own_o1_def, REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`] sym_bump_prepared_local_emit_own_at)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
