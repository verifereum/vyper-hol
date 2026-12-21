(* TopLevelName allocation and the zero-prefix loop header, on one run. *)
Theory bodyFullToplevelSlotEntry
Ancestors
  exprSimAlloc allocationPtr bufferAllocationExecution venomMemDefs
  exprPtrUnwrapEnsureShape exprPtrUnwrapFrames createSourceCallback
   exprPtrUnwrapLoopEntry exprPtrUnwrapStorageEntry
  exprPtrUnwrapScalarSegments exprPtrUnwrapScalarEdges exprPtrUnwrapBackedge
  exprPtrUnwrapRuntimeFrame exprPtrUnwrapFrames exprPtrUnwrapCondition
  exprPtrUnwrapLoopInvariant
  fragGasSeqPtr fragGasOriginPtr fragGasOrigin fragGasPathMem gasEvents
  memSafeRun fragExecMem instMemFrontier unitTransformDefs fragGasPathPtr ptrSafetyTransport
  exprLowering exprLoweringProps slotCopyExecution copyExecution
  ptrDiscipline ptrSafeRun bodyPtrDefs venomExecSemantics venomState venomInst
  codegenRel contextCodegenRel finite_map pred_set list rich_list arithmetic words
  bodyFullUnwrapRun[qualified] exprPtrCodeCopyInduction[qualified]
  bodyImmutableCopyMemory[qualified] entrySinkExtraction[qualified] bodyMemEcArithPrefix[qualified]
  exprPtrUnwrapCodeCopyShape[qualified] exprPtrCodeCopyEndpoint[qualified]
  exprPtrCodeCopyFrame[qualified]

Theorem toplevel_slot_copy_initial_path[local]:
  compile_expr cenv ty (TopLevelName ann nsid) ca = (place,cb) /\
  ~s.vs_halted /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = cs.cs_current_insts ++ slot_copy_init_insts cs /\
  s.vs_inst_idx = LENGTH cs.cs_current_insts /\
  run_inst_seq [mk_inst cs.cs_next_id ASSIGN [Lit 0w] [slot_copy_var cs 0]] s = OK t /\
  inst_seq_ptr F D lo ctx fn PG G tn
    [mk_inst cs.cs_next_id ASSIGN [Lit 0w] [slot_copy_var cs 0]] s G1 tn1 /\
  t = update_var (slot_copy_var cs 0) 0w s /\
  allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) ==>
  gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (slot_copy_initial cs s),G1,tn1)
Proof
  strip_tac >>
  drule_at (Pat `inst_seq_ptr F _ _ _ _ _ _ _ _ _ _ _`) (Q.INST [`retaint` |-> `F`] run_inst_seq_gas_origin_ptr_path) >>
  disch_then (qspecl_then [`explicit`,`t`,`bb`] mp_tac) >>
  (impl_tac >- simp[slot_copy_init_insts_def, mk_inst_def, is_terminator_def,
    DROP_LENGTH_APPEND, eval_operand_def, run_inst_seq_mem_ok_def, step_inst_base_opcode_eqs, inst_mem_below_frontier_def,
    inst_dload_in_section_def, source_memory_read_ranges_def, source_memory_write_ranges_def,
    APPEND_EQ_CONS, memSafeRunTheory.dalloca_no_wrap_non_dalloca]) >>
  simp[mk_inst_def] >> strip_tac >>
  qabbrev_tac `u = t with vs_inst_idx := s.vs_inst_idx+1` >>
  `~u.vs_halted /\ u.vs_current_bb = s.vs_current_bb` by
    gvs[Abbr `u`, update_var_def] >>
  `get_instruction bb u.vs_inst_idx =
    SOME (mk_inst (cs.cs_next_id+1) JMP [Label (slot_copy_cond cs)] [])` by
    simp[Abbr `u`, slot_copy_init_insts_def, get_instruction_def, EL_APPEND_EQN] >>
  `gas_path_ptr_edge F D lo ctx fn PG G1 tn1 u 0 G1 tn1
    (OK (jump_to (slot_copy_cond cs) u))` by
    (irule copy_jmp_counted_edge >> simp[Abbr `u`] >>
     qexists `cs.cs_next_id+1` >>
     simp[slot_copy_init_insts_def, get_instruction_def, EL_APPEND_EQN]) >>
  `gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) (u,G1,tn1) []
    (OK (jump_to (slot_copy_cond cs) u),G1,tn1)` by
    (simp[gas_origin_ptr_edge_def] >> irule gas_path_mem_edge_zero_origin >>
     qpat_x_assum `gas_path_ptr_edge F _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[gas_path_ptr_edge_def, gas_path_mem_edge_def] >> strip_tac >>
     `mem_safe_step fuel ctx (mk_inst (cs.cs_next_id+1) JMP [Label (slot_copy_cond cs)] []) u` by
       simp[mem_safe_step_non_invoke, inst_mem_below_frontier_def, inst_dload_in_section_def,
         source_memory_read_ranges_def, source_memory_write_ranges_def, mk_inst_def] >>
     metis_tac[]) >>
  `jump_to (slot_copy_cond cs) u = slot_copy_initial cs s` by
    simp[Abbr `u`, slot_copy_initial_def, jump_to_def, update_var_def] >>
  `~(slot_copy_initial cs s).vs_halted` by simp[slot_copy_initial_def, jump_to_def, update_var_def] >>
  drule gas_origin_ptr_path_append >>
  disch_then (qspecl_then [`u`,`G1`,`tn1`,`[]`] mp_tac) >>
  simp[Abbr `u`] >> disch_then irule >>
  irule (SRULE [] (Q.INST [`left` |-> `[]`, `right` |-> `[]`]
    (SPEC_ALL (cj 2 gas_origin_ptr_path_rules)))) >>
  qexistsl [`G1`,`slot_copy_initial cs s`,`tn1`] >>
  gvs[] >> irule (cj 1 gas_origin_ptr_path_rules) >> simp[]
QED

Theorem toplevel_slot_copy_initial_joint:
  compile_expr cenv ty (TopLevelName ann nsid) ca = (place,cb) /\
  n < 2**256 /\ w2n (d:bytes32)+32*n < 2**256 /\
  create_memory_snapshot regions s /\
  EVERY (\(off,bs). off+LENGTH bs <= LENGTH s.vs_memory /\
    (off+LENGTH bs <= w2n d \/ w2n d+32*n <= off)) regions /\
  slot_copy_external cs (Var root) /\ ptr_covers G tn root s (32*n) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = cs.cs_current_insts ++ slot_copy_init_insts cs /\
  s.vs_inst_idx = LENGTH cs.cs_current_insts /\ ~s.vs_halted /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?G1 tn1.
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
       (OK (slot_copy_initial cs s),G1,tn1)) /\
    slot_copy_inv cs load s p d n regions 0 (slot_copy_initial cs s) /\
    slot_copy_ghost_inv cs load p d root n G tn 0 G1 tn1 (slot_copy_initial cs s) /\
    allocas_from lo (slot_copy_initial cs s) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp (slot_copy_initial cs s))
Proof
  strip_tac >>
  mp_tac (Q.INST [`id` |-> `cs.cs_next_id`, `arg` |-> `Lit 0w`,
    `tmp` |-> `slot_copy_var cs 0`, `x` |-> `0w`, `D` |-> `ARB`]
    (SPEC_ALL copy_assign_segment)) >>
  (impl_tac >- simp[eval_operand_def, op_taint_def]) >> strip_tac >>
  qexistsl [`Gf`,`tnf`] >> reverse conj_tac
  >- (conj_tac >- simp[slot_copy_initial_invariant] >> conj_tac
      >- (irule copy_initial_ghost_frame >> simp[] >> metis_tac[]) >>
      gvs[slot_copy_initial_def, allocas_from_def, allocas_below_fmp_def,
          jump_to_def, update_var_def] >> metis_tac[]) >>
  rpt gen_tac >>
  `inst_seq_ptr F D lo ctx fn PG G tn
    [mk_inst cs.cs_next_id ASSIGN [Lit 0w] [slot_copy_var cs 0]] s Gf tnf` by
    (gvs[inst_seq_ptr_def] >> simp[ptr_inst_ok_copy_assign, eval_operand_def, op_taint_def]) >>
  irule toplevel_slot_copy_initial_path >> simp[] >> metis_tac[]
QED
