(* Mode-dependent emitters for the shared named-source dispatch. *)
Theory symEmitNamedOwn
Ancestors symEmitSim symEmitCodecopyOwn
  symEmitNamedDispatch symEmitCodesizeOwn list codegenSymO2Mode codegenSymO2Rel

Theorem sym_named_source_emit_mode_conditional_at:
  (!cs ss. R cs ss ==>
    ss.sym_base.as_pc = cs.as_pc /\
    LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack) /\
  (!cs ss ai cs'. R cs ss /\ asm_block_at p cs.as_pc [ai] /\
    asm_step slo o2pc ai cs = AsmOK cs' /\
    (!msg. (if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own ai ss
            else if allow_own then sym_step_own p env own ai ss
            else sym_step p env ai ss) <> SymBad msg) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss') /\
  (!n cs ss ss'. R cs ss /\ sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps slo o2pc p n cs = AsmOK cs' /\ R cs' ss') /\
  (!cs ss cs' dw l d nw tail. R cs ss /\
    asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
    asm_step slo o2pc (AsmOp "CODECOPY") cs = AsmOK cs' /\
    ss.sym_stack = Val dw :: Lab l d :: Val nw :: tail /\
    sym_data_label p env l /\ sym_delta_ok d /\
    (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n dw) (w2n nw) b) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail) /\
  (!cs ss cs' dw sw nw tail. allow_own /\ R cs ss /\
    asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
    asm_step slo o2pc (AsmOp "CODECOPY") cs = AsmOK cs' /\
    ss.sym_stack = Val dw :: Val sw :: Val nw :: tail /\
    (!b. b IN FDOM ss.sym_mem_labels ==> ~in_mem_range (w2n dw) (w2n nw) b) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ ss'.sym_stack = tail) /\
  (!cs ss cs' ss'. R cs ss /\
    sym_step_op_own p env own "CODESIZE" ss = SymOK ss' /\
    asm_step slo o2pc (AsmOp "CODESIZE") cs = AsmOK cs' ==>
    R cs' ss') /\
  (inst.inst_opcode = CODESIZE ==> allow_own /\
    sym_step_op_own p env own "CODESIZE" ss = SymOK
      (ss with <|sym_base := asm_next ss.sym_base;
                 sym_stack := Val (n2w (LENGTH own)) :: ss.sym_stack|>)) /\
  R cs ss /\ sym_kinds_ok_at sh cplan fn ret srest ps ss /\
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
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!cs ss. R cs ss ==> ss.sym_base.as_pc = cs.as_pc` by metis_tac[] >>
  `!cs ss. R cs ss ==>
    LIST_REL (\sv w. sval_conc slo sv = SOME w) ss.sym_stack cs.as_stack` by metis_tac[] >>
  `!n start_c start_s end_c end_s. R start_c start_s /\
    sym_steps_mode_at sh allow_own p env own n start_s = SymOK end_s /\
    asm_steps slo o2pc p n start_c = AsmOK end_c ==> R end_c end_s` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!n cs ss ss'. _ ==> ?cs'. _`
       (qspecl_then [`n`, `start_c`, `start_s`, `end_s`] mp_tac) >>
     simp[]) >>
  drule_at (Pat `asm_step _ _ (AsmOp _) _ = _`) sym_named_source_emit_dispatch_at >>
  disch_then (drule_at (Pat `!op. MEM op selected ==> eval_operand op st = operand_val st vlo op`)) >>
  disch_then (drule_at (Pat `qs = ps with ps_stack := FOLDL _ _ _`)) >>
  disch_then (drule_at (Pat `ps.ps_stack = residual ++ selected`)) >>
  disch_then irule >> rpt conj_tac >> IF (first_assum ACCEPT_TAC) all_tac all_tac >>
  rpt gen_tac
  >~ [`ss.sym_base.as_pc = cs.as_pc (* g *)`] >- metis_tac[]
  >~ [`inst.inst_opcode <> CODECOPY /\ inst.inst_opcode <> CODESIZE /\ _ ==> _ (* g *)`]
  >- (disch_then (map_every assume_tac o CONJUNCTS) >>
      mp_tac sym_named_numeric_source_emit_core_at >>
      impl_tac >- (rpt conj_tac >> asm_rewrite_tac [] >> Cases_on `allow_own` >> fs[]) >>
      simp[])
  >~ [`inst.inst_opcode = CODECOPY /\ _ ==> _ (* g *)`]
  >- (disch_then (map_every assume_tac o CONJUNCTS) >>
      rename1 `inst.inst_operands = [dst; src; sz]` >>
      mp_tac symEmitSimTheory.sym_codecopy_source_emit_core >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp[])
  >~ [`inst.inst_opcode = ADD /\ _ ==> _ (* g *)`]
  >- (disch_then (map_every assume_tac o CONJUNCTS) >>
      `sym_data_label p env "code_end"` by
        (Cases_on `sh` >> fs[] >> fs[MEM] >> metis_tac[]) >>
      mp_tac (Q.INST [`op` |-> `op`, `x` |-> `x`, `sh` |-> `sh`]
        symEmitSimTheory.sym_code_end_add_source_emit_core) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp[])
  >~ [`inst.inst_opcode = CODESIZE /\ _ ==> _ (* g *)`]
  >- (disch_then (map_every assume_tac o CONJUNCTS) >>
      qpat_assum `inst.inst_opcode = CODESIZE ==> _` (drule_then strip_assume_tac) >>
      drule_all sym_codesize_source_emit_kernel_at >> simp[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `allow_own = T` by (Cases_on `allow_own` >> fs[]) >>
  `!l. data_ptr_var fn l T y ==> sym_data_label p env l` by
    (fs[] >> rpt strip_tac >> first_x_assum irule >> simp[] >> fs[MEM] >> metis_tac[]) >>
  qpat_x_assum `sh = ShapeO2` SUBST_ALL_TAC >>
  qpat_x_assum `allow_own = T` SUBST_ALL_TAC >>
  qpat_assum `if T then label_flow_own_ok_at _ _ else _`
    (assume_tac o PURE_REWRITE_RULE [COND_CLAUSES]) >>
  mp_tac (Q.INST [`op` |-> `op`, `x` |-> `x`, `y` |-> `y`]
    symEmitSimTheory.sym_ptr_add_source_emit_core_o2) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
