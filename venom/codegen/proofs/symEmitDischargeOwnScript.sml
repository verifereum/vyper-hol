(* Discharged relocated/own source emission boundaries. *)
Theory symEmitDischargeOwn
Ancestors symEmitSourceOwn symEmitCodecopyOwn symEmitNamedOwn asmSymModeOwn
  asmSymBridge asmSymForwardOwn asmSymOwnStep asmSymOwnCode asmSymSem asmSem
  codegenSymRel symEmitSim
  symEmitStoreOwn codegenSymO2Mode codegenSymStaticAt codeJumpMap asmSymTable

Theorem sym_codecopy_data_replay_mode:
  asm_static_wf_tbl p /\ code_jump_map_ok p slo o2pc /\
  asm_sym_rel_own_at sh slo p env own cs ss /\
  asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
  asm_step slo o2pc (AsmOp "CODECOPY") cs = AsmOK cs' /\
  ss.sym_stack = Val dw :: Lab l d :: Val nw :: tail /\
  sym_data_label p env l /\ sym_delta_ok d /\
  (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n dw) (w2n nw) b) ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\
    asm_sym_rel_own_at sh slo p env own cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail
Proof
  strip_tac >>
  irule (Q.INST [`R` |-> `asm_sym_rel_own_at sh slo p env own`]
    sym_codecopy_data_replay_mode_conditional) >>
  simp[] >> conj_tac
  >- (Cases_on `sh` >> simp[asm_sym_rel_own_at_def] >> metis_tac[asm_sym_rel_own_pc]) >>
  qexistsl [`cs`, `o2pc`] >> simp[] >>
  rpt strip_tac >> drule_all asm_sym_steps_mode_sim_at >> simp[]
QED

Theorem sym_codecopy_value_replay_mode:
  asm_static_wf_tbl p /\ code_jump_map_ok p slo o2pc /\
  allow_own /\ asm_sym_rel_own_at sh slo p env own cs ss /\
  asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
  asm_step slo o2pc (AsmOp "CODECOPY") cs = AsmOK cs' /\
  ss.sym_stack = Val dw :: Val sw :: Val nw :: tail /\
  (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n dw) (w2n nw) b) ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\
    asm_sym_rel_own_at sh slo p env own cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail
Proof
  strip_tac >>
  `asm_block_at p ss.sym_base.as_pc [AsmOp "CODECOPY"]` by
    (Cases_on `sh` >> gvs[asm_sym_rel_own_at_def] >>
     metis_tac[asm_sym_rel_own_pc]) >>
  `sym_steps_mode_at sh allow_own p env own 1 ss =
    sym_step_own p env own (AsmOp "CODECOPY") ss` by
    (drule sym_steps_mode_at_single >> simp[sym_step_own_tbl_def]) >>
  `asm_steps slo o2pc p 1 cs = AsmOK cs'` by
    (gvs[asm_block_at_def] >>
     pure_rewrite_tac [numLib.num_CONV ``1:num``] >>
     pure_once_rewrite_tac [asm_steps_def] >> simp[asm_steps_def]) >>
  gvs[sym_step_own_def, sym_step_op_own_def, sym_codecopy_own_def,
      asm_copy_to_mem_def, sym_lift_def, mem_labels_clear_disjoint,
      asm_next_def] >>
  drule_all asm_sym_steps_mode_sim_at >> simp[]
QED

Theorem sym_initial_fmp_source_emit_mode:
  asm_static_wf p /\ code_labels_agree p lo /\
  asm_sym_rel_own lo p env own cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  inst.inst_opcode = INITIAL_FMP /\ inst.inst_outputs = [x] /\
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  qs = ps with ps_stack := stack_push (Var x) ps.ps_stack /\
  asm_block_at p ss.sym_base.as_pc [AsmPush (encode_num_bytes initial_fmp)] /\
  asm_steps lo (build_offset_to_pc p) p 1 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 1 ss = SymOK ss' /\
    asm_sym_rel_own lo p env own cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!n cs ss ss'. asm_sym_rel_own lo p env own cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (build_offset_to_pc p) p n cs = AsmOK cs' /\
      asm_sym_rel_own lo p env own cs' ss'` by
    (rpt strip_tac >> drule_all asm_sym_steps_mode_sim >> simp[]) >>
  drule_all sym_initial_fmp_source_emit_own_conditional >> simp[]
QED

Theorem sym_assert_source_emit_mode:
  asm_static_wf p /\ code_labels_agree p slo /\
  (inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE) /\
  step_inst fuel ctx inst vs = OK vs' /\ opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_sym_rel_own slo p env own cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  qs = ps with ps_stack := stack_pop 1 ps.ps_stack /\
  (inst.inst_opcode = ASSERT ==>
    asm_block_at p ss.sym_base.as_pc
      [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"]) /\
  (inst.inst_opcode = ASSERT_UNREACHABLE ==>
    asm_block_at p ss.sym_base.as_pc
      [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl] /\
    INDEX_OF (AsmLabel lbl) p = SOME (ss.sym_base.as_pc + 3)) /\
  asm_steps slo (build_offset_to_pc p) p 3 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 3 ss = SymOK ss' /\
    asm_sym_rel_own slo p env own cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!n cs ss ss'. asm_sym_rel_own slo p env own cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' /\
      asm_sym_rel_own slo p env own cs' ss'` by
    (rpt strip_tac >> drule_all asm_sym_steps_mode_sim >> simp[]) >>
  drule_all sym_assert_source_emit_own_conditional >> simp[]
QED

Theorem sym_bump_source_emit_mode:
  asm_static_wf p /\ code_labels_agree p slo /\
  inst.inst_opcode = BUMP /\ inst.inst_operands = [base_op; size_op] /\
  inst.inst_outputs = [ptr; next] /\ ssa_form fn /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_sym_rel_own slo p env own cs ss /\ sym_kinds_ok cplan fn ret srest ps ss /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  qs = ps with ps_stack := stack_push (Var next)
    (stack_push (Var ptr) (stack_pop 2 ps.ps_stack)) /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "DUP2"; AsmOp "ADD"] /\
  asm_steps slo (build_offset_to_pc p) p 2 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 2 ss = SymOK ss' /\
    asm_sym_rel_own slo p env own cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!n cs ss ss'. asm_sym_rel_own slo p env own cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' /\
      asm_sym_rel_own slo p env own cs' ss'` by
    (rpt strip_tac >> drule_all asm_sym_steps_mode_sim >> simp[]) >>
  drule_all symEmitStoreOwnTheory.sym_bump_source_emit_own_mode_conditional >> simp[]
QED

Theorem sym_istore_source_emit_mode:
  asm_static_wf p /\ code_labels_agree p slo /\
  inst.inst_opcode = ISTORE /\ inst.inst_operands = [dst; value] /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_sym_rel_own slo p env own cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  ps.ps_stack = residual ++ inst.inst_operands /\
  EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
  (!op. MEM op inst.inst_operands ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  context_source_memory_writes_disjoint cplan inst vs /\
  qs = ps with ps_stack := stack_pop 2 ps.ps_stack /\
  asm_block_at p ss.sym_base.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] /\
  asm_steps slo (build_offset_to_pc p) p 2 cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 2 ss = SymOK ss' /\
    asm_sym_rel_own slo p env own cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!n cs ss ss'. asm_sym_rel_own slo p env own cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps slo (build_offset_to_pc p) p n cs = AsmOK cs' /\
      asm_sym_rel_own slo p env own cs' ss'` by
    (rpt strip_tac >> drule_all asm_sym_steps_mode_sim >> simp[]) >>
  drule_all symEmitStoreOwnTheory.sym_istore_source_emit_own_mode_conditional >> simp[]
QED

Triviality asm_sym_step_mode_replay_o1:
  asm_static_wf p /\ code_labels_agree p lo /\
  asm_sym_rel_own lo p env own cs ss /\ asm_block_at p cs.as_pc [ai] /\
  asm_step lo (build_offset_to_pc p) ai cs = AsmOK cs' /\
  (!msg. (if allow_own then sym_step_own p env own ai ss
          else sym_step p env ai ss) <> SymBad msg) ==>
  ?ss'. sym_steps_mode allow_own p env own 1 ss = SymOK ss' /\
    asm_sym_rel_own lo p env own cs' ss'
Proof
  strip_tac >>
  `asm_static_wf_tbl p` by fs[asm_static_wf_iff_tbl] >>
  `code_jump_map_ok p lo (build_offset_to_pc p)` by
    (irule code_jump_map_ok_at_static_wf >> fs[fnPlanPlaceRevertPostambleTheory.code_labels_agree_def]) >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`]
      asm_sym_step_mode_replay)) >> simp[]
QED

Theorem sym_log_source_emit_mode:
  asm_static_wf p /\ code_labels_agree p slo /\
  inst.inst_opcode = LOG /\ inst.inst_operands = Lit tc :: selected /\
  LENGTH selected = w2n tc + 2 /\ REVERSE selected = off :: len :: topics /\
  ALOOKUP log_table name = SOME (w2n tc) /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ fn_shape_ok fn /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  asm_sym_rel_own slo p env own cs ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  venom_asm_rel lo ps (frame_view fn ra vs with vs_memory := m) cs /\
  venom_asm_rel lo qs vsout cs' /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) lo op) /\
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs /\
  qs = ps with ps_stack := stack_pop (LENGTH selected) ps.ps_stack /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step slo (build_offset_to_pc p) (AsmOp name) cs = AsmOK cs' ==>
  ?ss'. sym_steps_mode allow_own p env own 1 ss = SymOK ss' /\
    asm_sym_rel_own slo p env own cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!cs ss ai cs'. asm_sym_rel_own slo p env own cs ss /\
    asm_block_at p cs.as_pc [ai] /\
    asm_step slo (build_offset_to_pc p) ai cs = AsmOK cs' /\
    (!msg. (if allow_own then sym_step_own p env own ai ss
            else sym_step p env ai ss) <> SymBad msg) ==>
    ?ss'. sym_steps_mode allow_own p env own 1 ss = SymOK ss' /\
      asm_sym_rel_own slo p env own cs' ss'` by
    (rpt strip_tac >> drule_all asm_sym_step_mode_replay_o1 >> simp[]) >>
  drule_all sym_log_source_emit_own_conditional >> simp[]
QED

Theorem sym_named_source_emit_mode_at:
  asm_static_wf_tbl p /\ code_jump_map_ok p slo o2pc /\
  (inst.inst_opcode = CODESIZE ==> allow_own) /\
  asm_sym_rel_own_at sh slo p env own cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step slo o2pc (AsmOp name) cs = AsmOK cs' /\
  asm_steps slo o2pc p 1 cs = AsmOK cs' /\
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  step_inst fuel ctx inst vs = OK vs' /\
  ~is_pre_codegen_opcode inst.inst_opcode /\ inst.inst_opcode <> GAS /\
  (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
  opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\
  MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
  venom_asm_rel vlo ps (frame_view fn ra vs with vs_memory := m) cs /\
  venom_asm_rel vlo qs vsout cs' /\
  qs = ps with ps_stack := FOLDL (\stk out. stack_push (Var out) stk)
    (stack_pop (LENGTH selected) ps.ps_stack) inst.inst_outputs /\
  source_memory_reads_disjoint cplan inst vs /\
  context_source_memory_writes_disjoint cplan inst vs /\
  (case sh of
     ShapeO1 => sym_data_label p env "code_end" /\
       (MEM (Label "runtime_begin") inst.inst_operands ==>
        sym_data_label p env "runtime_begin")
   | ShapeO2 => !l.
       MEM (Label l) inst.inst_operands \/
       (?x z. MEM (Var x) inst.inst_operands /\ data_ptr_var fn l z x) ==>
       sym_data_label p env l) /\
  (case sh of
     ShapeO1 => !dst x sz w off. inst.inst_opcode = CODECOPY /\
       inst.inst_operands = [dst; Var x; sz] /\ code_end_var fn x /\
       eval_operand (Var x) vs = SOME w /\ FLOOKUP slo "code_end" = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2
   | ShapeO2 => !dst x sz l z w off. inst.inst_opcode = CODECOPY /\
       inst.inst_operands = [dst; Var x; sz] /\ data_ptr_var fn l z x /\
       eval_operand (Var x) vs = SOME w /\ FLOOKUP slo l = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2) ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\
    asm_sym_rel_own_at sh slo p env own cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!cs ss. asm_sym_rel_own_at sh slo p env own cs ss ==>
    ss.sym_base.as_pc = cs.as_pc /\
    LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack` by
    (Cases_on `sh` >> simp[asm_sym_rel_own_at_def, asm_sym_rel_own_def] >>
     rpt strip_tac >> simp[]) >>
  `!cs ss ai cs'. asm_sym_rel_own_at sh slo p env own cs ss /\
    asm_block_at p cs.as_pc [ai] /\
    asm_step slo o2pc ai cs = AsmOK cs' /\
    (!msg. (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own ai ss
            else if allow_own then sym_step_own p env own ai ss
            else sym_step p env ai ss) <> SymBad msg) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\
      asm_sym_rel_own_at sh slo p env own cs' ss'` by
    (rpt strip_tac >> drule_all asm_sym_step_mode_replay >> simp[]) >>
  `!n cs ss ss'. asm_sym_rel_own_at sh slo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps slo o2pc p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh slo p env own cs' ss'` by
    (rpt strip_tac >> drule_all asm_sym_steps_mode_sim_at >> simp[]) >>
  `!cs ss cs' dw l d nw tail. asm_sym_rel_own_at sh slo p env own cs ss /\
    asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
    asm_step slo o2pc (AsmOp "CODECOPY") cs = AsmOK cs' /\
    ss.sym_stack = Val dw :: Lab l d :: Val nw :: tail /\
    sym_data_label p env l /\ sym_delta_ok d /\
    (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n dw) (w2n nw) b) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\
      asm_sym_rel_own_at sh slo p env own cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail` by
    (rpt strip_tac >>
     drule_all (Q.INST [`allow_own` |-> `allow_own`] sym_codecopy_data_replay_mode) >>
     simp[]) >>
  `!cs ss cs' dw sw nw tail. allow_own /\ asm_sym_rel_own_at sh slo p env own cs ss /\
    asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
    asm_step slo o2pc (AsmOp "CODECOPY") cs = AsmOK cs' /\
    ss.sym_stack = Val dw :: Val sw :: Val nw :: tail /\
    (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n dw) (w2n nw) b) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\
      asm_sym_rel_own_at sh slo p env own cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail` by
    (rpt strip_tac >> drule_all sym_codecopy_value_replay_mode >> simp[]) >>
  `!start_c start_s end_c end_s. asm_sym_rel_own_at sh slo p env own start_c start_s /\
    sym_step_op_own p env own "CODESIZE" start_s = SymOK end_s /\
    asm_step slo o2pc (AsmOp "CODESIZE") start_c = AsmOK end_c ==>
    asm_sym_rel_own_at sh slo p env own end_c end_s` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     irule asm_sym_rel_own_at_preserved >>
     conj_tac
     >- (`asm_sym_rel_own slo p env own start_c start_s` suffices_by
           (strip_tac >> drule sym_codesize_own_sim >>
            disch_then (qspec_then `o2pc` mp_tac) >> gvs[asm_step_def]) >>
         Cases_on `sh` >> fs[asm_sym_rel_own_at_def]) >>
     metis_tac[]) >>
  `inst.inst_opcode = CODESIZE ==> allow_own /\
    sym_step_op_own p env own "CODESIZE" ss = SymOK
      (ss with <|sym_base := asm_next ss.sym_base;
                 sym_stack := Val (n2w (LENGTH own)) :: ss.sym_stack|>)` by
    simp[sym_step_op_own_def, sym_set_stack_def] >>
  mp_tac (Q.INST [`R` |-> `asm_sym_rel_own_at sh slo p env own`]
    symEmitNamedOwnTheory.sym_named_source_emit_mode_conditional_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
