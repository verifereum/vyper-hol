(* Shared terminal safety at supplied offsets, for either symbolic mode. *)
Theory symControlTerminalSafetyOwn
Ancestors
  asmSymBridge[qualified,ignore_grammar] codegenSymRel codegenSymOwnRel
  symControlWordStackOwn symFrameControlFacts asmSymOwnCode asmSplice frameRel contextCodegenRel
  unitShapeDefs stackPlanGen stackPlanTypes planExec asmSem asmSymSem
  venomExecSemantics venomInst venomState frameViewFacts genFrameSim emitSim fnFrameBoundaryInvoke
  symEmitSim symInstKinds codegenSymO2Rel codegenSymO2Mode codegenSymStaticAt
  asmSymTable[qualified,ignore_grammar] asmSymTableProps

(* Parser abbreviations for the existing structural bridge interfaces. *)
val terminal_bridge_core_tm = let
  val (params, body) = strip_forall (concl asmSymBridgeTheory.asm_sym_rel_core_pc)
  val core = fst (dest_imp body)
  fun named n = case List.filter (fn v => fst (dest_var v) = n) (free_vars core) of
      [v] => v | _ => raise Fail ("missing bridge parameter " ^ n)
in list_mk_abs (params @ [named "cs", named "ss"], core) end;
val terminal_bridge_result_tm = let
  val body = lhs (concl asmSymBridgeTheory.asm_sym_step_rel_core_canonical)
  val rel = ``asm_sym_rel p env``
  val r = mk_var ("R", type_of rel)
  val body = subst [rel |-> r] body
  fun named n = case List.filter (fn v => fst (dest_var v) = n) (free_vars body) of
      [v] => v | _ => raise Fail ("missing result parameter " ^ n)
in list_mk_abs ([r, named "sr", named "cr"], body) end;
val _ = Parse.temp_overload_on ("bridge_core", terminal_bridge_core_tm);
val _ = Parse.temp_overload_on ("bridge_result", terminal_bridge_result_tm);

Theorem source_memory_range_label_free:
  !cp labs inst vs off sz.
  (!b. b IN FDOM labs ==> context_spill_byte cp b) /\
  source_memory_reads_disjoint cp inst vs /\
  MEM (off,sz) (source_memory_read_ranges inst vs) ==>
  ~mem_labels_hit labs (in_mem_range off sz)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  gvs[mem_labels_hit_def, in_mem_range_def] >>
  rename1 `source_memory_reads_disjoint cplan inst vs` >>
  rename1 `byte IN FDOM labs` >>
  `context_spill_byte cplan byte` by metis_tac[] >>
  fs[context_spill_byte_def, source_memory_reads_disjoint_def,
     listTheory.EVERY_MEM] >>
  first_x_assum (qspec_then `(off,sz)` mp_tac) >> simp[] >>
  goal_assum (drule_at Any) >> decide_tac
QED

Theorem terminal_source_memory_reads_safe:
  !cp.
  MEM inst.inst_opcode [STOP; RETURN; SELFDESTRUCT; REVERT; INVALID;
    CREATE; CREATE2; RETURNDATACOPY; CALL; STATICCALL; DELEGATECALL] /\ inst_wf inst /\
  eval_operands inst.inst_operands vs = SOME args /\
  venom_to_evm_name inst.inst_opcode = SOME name /\
  (!b. b IN FDOM labs ==> context_spill_byte cp b) /\
  source_memory_reads_disjoint cp inst vs /\
  context_source_memory_writes_disjoint cp inst vs ==>
  ~mem_labels_hit labs (asm_op_mem_reads name args)
Proof
  gen_tac >> strip_tac >>
  Cases_on `MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL]`
  >- (`MEM inst.inst_opcode [ILOAD; MLOAD; SHA3; MSTORE; MSTORE8; MCOPY;
         CALLDATACOPY; RETURNDATACOPY; CODECOPY; EXTCODECOPY;
         CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]` by gvs[listTheory.MEM] >>
      `!b. asm_op_mem_reads name args b ==>
        source_memory_read_byte inst vs b \/
        (?rng. MEM rng (source_memory_write_ranges inst vs) /\ byte_in_memory_range rng b)` by
        metis_tac[memory_family_source_read_coverage] >>
      simp[mem_labels_hit_def] >>
      metis_tac[source_read_byte_no_labels, source_write_byte_no_labels]) >>
  fs[listTheory.MEM] >>
  gvs[venomWfTheory.inst_wf_def, asmIRTheory.venom_to_evm_name_def,
      asm_op_mem_reads_def, asmSemTheory.log_table_def, mem_labels_hit_def,
      listTheory.LENGTH_EQ_NUM_compute, eval_operands_def, AllCaseEqs()] >>
  irule (SRULE [mem_labels_hit_def] source_memory_range_label_free) >>
  goal_assum (drule_at (Pat `source_memory_reads_disjoint _ _ _`)) >>
  simp[contextCodegenRelTheory.source_memory_read_ranges_def,
       contextCodegenRelTheory.memory_range_of_operands_def]
QED

Theorem mem_labels_clear_read_safe:
  ~mem_labels_hit (mem_labels_clear labs P) P
Proof
  simp[mem_labels_hit_def, mem_labels_clear_def, finite_mapTheory.FDOM_DRESTRICT] >>
  metis_tac[]
QED

Theorem sym_terminal_mode_at_from_mode:
  sym_terminal (sym_steps_mode allow_own p env own n ss) ==>
  sym_terminal (sym_steps_mode_at sh allow_own p env own n ss)
Proof
  Cases_on `sh` >> Cases_on `allow_own` >>
  simp[sym_steps_mode_at_def, sym_steps_mode_def] >>
  strip_tac >>
  `!e. sym_steps_own p env own n ss <> SymBad e` by
    (Cases_on `sym_steps_own p env own n ss` >> gvs[sym_terminal_def]) >>
  drule asmSymTablePropsTheory.sym_steps_own_tbl_lift >> simp[]
QED

Theorem sym_steps_terminal_extend_mode_at:
  sym_terminal (sym_steps_mode_at sh allow_own p env own n ss) ==>
  sym_steps_mode_at sh allow_own p env own (n + k) ss =
    sym_steps_mode_at sh allow_own p env own n ss
Proof
  simp[sym_steps_mode_at_add] >>
  Cases_on `sym_steps_mode_at sh allow_own p env own n ss` >> simp[sym_terminal_def]
QED

Theorem sym_step_concrete_word_prefix:
  ss.sym_stack = MAP Val args ++ tail /\ LENGTH args = asm_op_arity name /\
  ~mem_labels_hit ss.sym_mem_labels (asm_op_mem_reads name args) ==>
  sym_step_concrete name ss =
    sym_lift (LENGTH args)
      (mem_labels_clear ss.sym_mem_labels (asm_op_mem_writes name args)) ss
      (asm_step_op FEMPTY name (ss.sym_base with as_stack := args))
Proof
  strip_tac >>
  `OPT_MMAP sval_val (MAP Val args) = SOME args` by
    (POP_ASSUM_LIST (K all_tac) >> Induct_on `args` >> simp[sval_val_def]) >>
  `TAKE (asm_op_arity name) ss.sym_stack = MAP Val args` by
    (qpat_x_assum `LENGTH args = _` (fn th => rewrite_tac[GSYM th]) >>
     simp[rich_listTheory.TAKE_APPEND]) >>
  simp[sym_step_concrete_def]
QED

Theorem sym_step_concrete_word_prefix_not_bad:
  ss.sym_stack = MAP Val args ++ tail /\ LENGTH args = asm_op_arity name /\
  ~mem_labels_hit ss.sym_mem_labels (asm_op_mem_reads name args) ==>
  sym_step_concrete name ss <> SymBad e
Proof
  strip_tac >> drule_all sym_step_concrete_word_prefix >> disch_then SUBST1_TAC >>
  Cases_on `asm_step_op FEMPTY name (ss.sym_base with as_stack := args)` >>
  simp[sym_lift_def]
QED

Theorem bridge_result_terminal:
  bridge_result R sr cr /\ (!e. sr <> SymBad e) /\
  ((?s. cr = AsmHalt s) \/ (?s. cr = AsmRevert s) \/ (?s. cr = AsmFault s)) ==>
  sym_terminal sr
Proof
  Cases_on `sr` >> Cases_on `cr` >> simp[sym_terminal_def]
QED

Theorem sym_terminal_opcode_concrete:
  MEM name ["STOP"; "RETURN"; "REVERT"; "INVALID"; "SELFDESTRUCT";
            "CREATE"; "CREATE2"; "RETURNDATACOPY"; "CALL"; "STATICCALL"; "DELEGATECALL"] ==>
  sym_step_op p env name ss = sym_step_concrete name ss
Proof
  simp[listTheory.MEM] >> strip_tac >>
  gvs[sym_step_op_def, asmSemTheory.dup_table_def, asmSemTheory.swap_table_def]
QED

Theorem sym_terminal_opcode_mode:
  MEM name ["STOP"; "RETURN"; "REVERT"; "INVALID"; "SELFDESTRUCT";
            "CREATE"; "CREATE2"; "RETURNDATACOPY"; "CALL"; "STATICCALL"; "DELEGATECALL"] ==>
  (if allow_own then sym_step_own p env own (AsmOp name) ss
   else sym_step p env (AsmOp name) ss) = sym_step_concrete name ss
Proof
  strip_tac >> Cases_on `allow_own` >>
  gvs[listTheory.MEM, sym_step_own_def, sym_step_op_own_def,
      sym_step_def, sym_terminal_opcode_concrete]
QED

Theorem sym_terminal_opcode_safe_mode:
  MEM name ["STOP"; "RETURN"; "REVERT"; "INVALID"; "SELFDESTRUCT";
            "CREATE"; "CREATE2"; "RETURNDATACOPY"; "CALL"; "STATICCALL"; "DELEGATECALL"] /\
  ss.sym_stack = MAP Val args ++ tail /\ LENGTH args = asm_op_arity name /\
  ~mem_labels_hit ss.sym_mem_labels (asm_op_mem_reads name args) ==>
  !e. (if allow_own then sym_step_own p env own (AsmOp name) ss
       else sym_step p env (AsmOp name) ss) <> SymBad e
Proof
  metis_tac[sym_terminal_opcode_mode, sym_step_concrete_word_prefix_not_bad]
QED

Theorem sym_terminal_step_transfer_mode_conditional_at:
  (!cs ss ai cr.
    bridge_core lo code_ok cs ss /\ asm_block_at p cs.as_pc [ai] /\
    asm_step lo o2pc ai cs = cr /\
    (!e. (if sh = ShapeO2 /\ allow_own then asmSymTable$sym_step_own_tbl p env own ai ss
         else if allow_own then sym_step_own p env own ai ss
         else sym_step p env ai ss) <> SymBad e) /\
    ((?s. cr = AsmHalt s) \/ (?s. cr = AsmRevert s) \/ (?s. cr = AsmFault s)) ==>
    bridge_result (bridge_core lo code_ok)
      (if sh = ShapeO2 /\ allow_own then asmSymTable$sym_step_own_tbl p env own ai ss
         else if allow_own then sym_step_own p env own ai ss
         else sym_step p env ai ss) cr) /\
  bridge_core lo code_ok cs ss /\
  asm_block_at p cs.as_pc [inst] /\
  asm_step lo o2pc inst cs = cr /\
  (!e. (if sh = ShapeO2 /\ allow_own then asmSymTable$sym_step_own_tbl p env own inst ss
         else if allow_own then sym_step_own p env own inst ss
         else sym_step p env inst ss) <> SymBad e) /\
  ((?s. cr = AsmHalt s) \/ (?s. cr = AsmRevert s) \/ (?s. cr = AsmFault s)) ==>
  sym_terminal (sym_steps_mode_at sh allow_own p env own 1 ss)
Proof
  disch_then assume_tac >>
  rpt (qpat_x_assum `_ /\ _` (CONJUNCTS_THEN assume_tac)) >>
  `ss.sym_base.as_pc = cs.as_pc` by
    gvs[asmSymBridgeTheory.asm_sym_rel_core_pc] >>
  `asm_block_at p ss.sym_base.as_pc [inst]` by simp[] >>
  `sym_steps_mode_at sh allow_own p env own 1 ss =
    (if sh = ShapeO2 /\ allow_own then asmSymTable$sym_step_own_tbl p env own inst ss
         else if allow_own then sym_step_own p env own inst ss
         else sym_step p env inst ss)` by
    (irule sym_steps_mode_at_single >> asm_rewrite_tac[]) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `!cs ss ai cr. _` (drule_all_then assume_tac) >>
  drule_all bridge_result_terminal >> simp[]
QED

Theorem sym_terminal_opcode_transfer_mode_conditional_at:
  (!cs ss ai cr.
    bridge_core lo code_ok cs ss /\ asm_block_at p cs.as_pc [ai] /\
    asm_step lo o2pc ai cs = cr /\
    (!e. (if sh = ShapeO2 /\ allow_own then asmSymTable$sym_step_own_tbl p env own ai ss
         else if allow_own then sym_step_own p env own ai ss
         else sym_step p env ai ss) <> SymBad e) /\
    ((?s. cr = AsmHalt s) \/ (?s. cr = AsmRevert s) \/ (?s. cr = AsmFault s)) ==>
    bridge_result (bridge_core lo code_ok)
      (if sh = ShapeO2 /\ allow_own then asmSymTable$sym_step_own_tbl p env own ai ss
         else if allow_own then sym_step_own p env own ai ss
         else sym_step p env ai ss) cr) /\
  bridge_core lo code_ok cs ss /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  MEM name ["STOP"; "RETURN"; "REVERT"; "INVALID"; "SELFDESTRUCT";
            "CREATE"; "CREATE2"; "RETURNDATACOPY"; "CALL"; "STATICCALL"; "DELEGATECALL"] /\
  ss.sym_stack = MAP Val args ++ tail /\ LENGTH args = asm_op_arity name /\
  ~mem_labels_hit ss.sym_mem_labels (asm_op_mem_reads name args) /\
  asm_step lo o2pc (AsmOp name) cs = cr /\
  ((?s. cr = AsmHalt s) \/ (?s. cr = AsmRevert s) \/ (?s. cr = AsmFault s)) ==>
  sym_terminal (sym_steps_mode_at sh allow_own p env own 1 ss)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `name <> "JUMP"` by fs[listTheory.MEM] >>
  drule_all sym_terminal_opcode_safe_mode >>
  disch_then (qspecl_then [`p`, `own`, `env`, `allow_own`] assume_tac) >>
  `!e. (if sh = ShapeO2 /\ allow_own then asmSymTable$sym_step_own_tbl p env own (AsmOp name) ss
         else if allow_own then sym_step_own p env own (AsmOp name) ss
         else sym_step p env (AsmOp name) ss) <> SymBad e` by
    (qpat_x_assum `!e. (if allow_own then _ else _) <> SymBad e` mp_tac >>
     qpat_assum `name <> "JUMP"` (fn th =>
       Cases_on `allow_own` >> simp_tac (srw_ss()) [th, asmSymTableTheory.sym_step_own_tbl_def])) >>
  mp_tac (Q.INST [`o2pc` |-> `o2pc`, `inst` |-> `AsmOp name`]
    sym_terminal_step_transfer_mode_conditional_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem label_flow_noncopy_operand_not_code_end_mode_at:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\
  inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> CODECOPY /\
  MEM (Var x) inst.inst_operands ==>
  ~data_ptr_at sh fn x \/
  (sh = ShapeO2 /\ inst.inst_opcode = ADD /\ ?l. data_ptr_var fn l T x)
Proof
  Cases_on `allow_own` >> simp[]
  >- (strip_tac >> drule_all ordinary_input_not_code_end_own >> simp[]) >>
  strip_tac >> gvs[] >> metis_tac[ordinary_input_not_code_end]
QED

Theorem ordinary_noncopy_operand_word_kind_mode_at:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\ opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\
  inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI /\
  inst.inst_opcode <> RET /\ inst.inst_opcode <> RETFMP /\
  inst.inst_opcode <> DRET /\ inst.inst_opcode <> CODECOPY /\
  MEM op inst.inst_operands /\ ~is_label_operand op /\
  op <> dead_stack_marker /\ op_kind_ok_at sh fn ret op sv ==>
  (?w. sv = Val w) \/ (sh = ShapeO2 /\ inst.inst_opcode = ADD /\ ?l. sv = Lab l 0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `op`
  >- (Cases_on `sh` >> gvs[op_kind_ok_at_def, op_kind_ok_def, dead_stack_marker_def])
  >- (rename1 `MEM (Var x) inst.inst_operands` >>
      drule_all frameViewFactsTheory.ordinary_operand_not_retpc >> strip_tac >>
      drule_all label_flow_noncopy_operand_not_code_end_mode_at >> strip_tac
      >- (disj1_tac >> Cases_on `sh` >> gvs[op_kind_ok_at_def, op_kind_ok_def]) >>
      gvs[] >>
      `data_ptr_at ShapeO2 fn x` by (simp[data_ptr_at_def] >> metis_tac[]) >>
      drule_all data_ptr_add_input_kind >> metis_tac[]) >>
  gvs[is_label_operand_def]
QED

Theorem terminal_operand_word_kind_mode_at:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\ opaque_use_ok fn /\
  (if allow_own then label_flow_own_ok_at sh ctx
   else sh = ShapeO1 /\ label_flow_ok ctx) /\
  label_positions_ok inst /\
  MEM inst.inst_opcode
    [STOP; RETURN; SELFDESTRUCT; REVERT; ASSERT; ASSERT_UNREACHABLE;
     INVALID; CREATE; CREATE2; RETURNDATACOPY; CALL; STATICCALL; DELEGATECALL] /\
  MEM op (compute_operands inst) /\ op <> dead_stack_marker /\
  op_kind_ok_at sh fn ret op sv ==> ?w. sv = Val w
Proof
  strip_tac >>
  `MEM op inst.inst_operands /\ ~is_label_operand op /\
   inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI /\
   inst.inst_opcode <> RET /\ inst.inst_opcode <> RETFMP /\
   inst.inst_opcode <> DRET /\ inst.inst_opcode <> CODECOPY /\
   inst.inst_opcode <> ADD` by
    (gvs[listTheory.MEM, compute_operands_def] >>
     gvs[label_positions_ok_def, listTheory.EVERY_MEM]) >>
  drule_all ordinary_noncopy_operand_word_kind_mode_at >> simp[]
QED

Theorem arranged_word_prepared_symbolic_stack_core_split_maps[local] =
  PURE_REWRITE_RULE [codegenSymRelTheory.op_kind_ok_at_o1, codegenSymRelTheory.sym_kinds_ok_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`]
      symControlWordStackOwnTheory.arranged_word_prepared_symbolic_stack_core_split_maps_at)

Theorem arranged_word_prepared_symbolic_stack_core:
  venom_asm_rel lo ps vs mid /\ ps.ps_stack = tail ++ operands /\
  EVERY (\op. op <> dead_stack_marker) operands /\
  (!op. MEM op operands ==> eval_operand op vs = operand_val vs lo op) /\
  eval_operands (REVERSE operands) vs = SOME values /\
  bridge_core lo code_ok (mid with as_stack := mid.as_stack ++ rest) ss /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  (!op sv. MEM op operands /\ op_kind_ok fn ret op sv ==> ?w. sv = Val w) ==>
  mid.as_stack = values ++ DROP (LENGTH operands) mid.as_stack /\
  ?suffix. ss.sym_stack = MAP Val values ++ suffix
Proof
  ACCEPT_TAC (arranged_word_prepared_symbolic_stack_core_split_maps
    |> Q.INST [`bridge_lo` |-> `lo`])
QED
