Theory codegenO2OperandKinds
Ancestors symControlTerminalSafetyOwn symControlForwardStackOwn symControlJumpOwn frameViewFacts asmSymBridge codegenRel codegenSymO2Mode codegenSymO2Rel o2UnitShapeDefs unitShapeDefs stackPlanTypes stackPlanGen codegenSymRel venomInst list

val control_bridge_core_tm = let
  val (params, body) = strip_forall (concl asmSymBridgeTheory.asm_sym_rel_core_pc)
  val core = fst (dest_imp body)
  fun named n = case List.filter (fn v => fst (dest_var v) = n) (free_vars core) of
      [v] => v | _ => raise Fail ("missing bridge parameter " ^ n)
in list_mk_abs (params @ [named "cs", named "ss"], core) end;
val _ = Parse.temp_overload_on ("bridge_core", control_bridge_core_tm);

Theorem ordinary_noncopy_operand_word_kind_mode_o2:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\ opaque_use_ok fn /\
  label_flow_mode_at ShapeO2 allow_own ctx /\
  inst.inst_opcode <> ADD /\ inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI /\
  inst.inst_opcode <> RET /\ inst.inst_opcode <> RETFMP /\
  inst.inst_opcode <> DRET /\ inst.inst_opcode <> CODECOPY /\
  MEM op inst.inst_operands /\ ~is_label_operand op /\
  op <> dead_stack_marker /\ op_kind_ok_at ShapeO2 fn ret op sv ==> ?w. sv = Val w
Proof
  strip_tac >> Cases_on `op` >>
  gvs[op_kind_ok_at_def, is_label_operand_def] >>
  rename1 `Var x <> dead_stack_marker` >>
  `~retpc_var fn x` by metis_tac[frameViewFactsTheory.ordinary_operand_not_retpc] >>
  `!l z. ~data_ptr_var fn l z x` by
    (fs[label_flow_mode_at_def, label_flow_own_ok_at_def] >>
     rpt strip_tac >> first_x_assum (qspecl_then [`fn`, `inst`] mp_tac) >>
     simp[] >> qexistsl [`x`, `l`, `z`] >> simp[]) >>
  gvs[]
QED

Theorem sym_revert_operand_kind_mode_o2:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  opaque_use_ok fn /\ label_flow_mode_at ShapeO2 allow_own ctx /\
  inst.inst_opcode = REVERT /\ MEM op inst.inst_operands /\ ~is_label_operand op /\
  op_kind_ok_at ShapeO2 fn ret op sv ==> ?w. sv = Val w
Proof
  strip_tac >>
  irule ordinary_noncopy_operand_word_kind_mode_o2 >>
  qexistsl [`allow_own`, `ctx`, `fn`, `inst`, `op`, `ret`] >>
  simp[] >> strip_tac >> gvs[dead_stack_marker_def, is_label_operand_def]
QED

Theorem sym_revert_operand_kind_mode_levels:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  opaque_use_ok fn /\ label_flow_mode_at lvl allow_own ctx /\
  inst.inst_opcode = REVERT /\ MEM op inst.inst_operands /\ ~is_label_operand op /\
  op_kind_ok_at lvl fn ret op sv ==> ?w. sv = Val w
Proof
  Cases_on `lvl`
  >- (simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] sym_revert_operand_kind_mode))
  >> MATCH_ACCEPT_TAC sym_revert_operand_kind_mode_o2
QED

Theorem sym_revert_source_stack_words_mode_o2:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  opaque_use_ok fn /\ label_flow_mode_at ShapeO2 allow_own ctx /\
  inst.inst_opcode = REVERT /\ inst.inst_operands = [dop;zop] /\
  EVERY (\op. ~is_label_operand op) inst.inst_operands /\
  LIST_REL (op_kind_ok_at ShapeO2 fn ret) (REVERSE (tail ++ [zop;dop])) top ==>
  ?d z ts. top = Val d :: Val z :: ts
Proof
  strip_tac >> gvs[REVERSE_APPEND, LIST_REL_CONS1] >>
  rename1 `op_kind_ok_at ShapeO2 fn ret dop sd` >>
  rename1 `op_kind_ok_at ShapeO2 fn ret zop szv` >>
  `(?w. sd = Val w) /\ (?w. szv = Val w)` by
    (conj_tac >> irule sym_revert_operand_kind_mode_o2 >> metis_tac[MEM]) >>
  gvs[]
QED

Theorem sym_revert_source_stack_words_mode_levels:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  opaque_use_ok fn /\ label_flow_mode_at lvl allow_own ctx /\
  inst.inst_opcode = REVERT /\ inst.inst_operands = [dop;zop] /\
  EVERY (\op. ~is_label_operand op) inst.inst_operands /\
  LIST_REL (op_kind_ok_at lvl fn ret) (REVERSE (tail ++ [zop;dop])) top ==>
  ?d z ts. top = Val d :: Val z :: ts
Proof
  Cases_on `lvl`
  >- (simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] sym_revert_source_stack_words_mode))
  >> MATCH_ACCEPT_TAC sym_revert_source_stack_words_mode_o2
QED

Theorem sym_jnz_condition_kind_mode_o2:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  fn_shape_ok_at ShapeO2 fn /\
  label_flow_mode_at ShapeO2 allow_own ctx /\
  inst.inst_opcode = JNZ /\
  inst.inst_operands = [cond_op; Label if_nz; Label if_z] /\
  ~is_label_operand cond_op /\ cond_op <> dead_stack_marker /\
  op_kind_ok_at ShapeO2 fn ret cond_op sv ==>
  ?w. sv = Val w
Proof
  strip_tac >> irule ordinary_noncopy_operand_word_kind_mode_o2 >>
  qexistsl [`allow_own`, `ctx`, `fn`, `inst`, `cond_op`, `ret`] >>
  fs[fn_shape_ok_at_def]
QED

Theorem sym_jnz_condition_kind_mode_levels:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  fn_shape_ok_at lvl fn /\
  label_flow_mode_at lvl allow_own ctx /\
  inst.inst_opcode = JNZ /\
  inst.inst_operands = [cond_op; Label if_nz; Label if_z] /\
  ~is_label_operand cond_op /\ cond_op <> dead_stack_marker /\
  op_kind_ok_at lvl fn ret cond_op sv ==>
  ?w. sv = Val w
Proof
  Cases_on `lvl`
  >- (simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] sym_jnz_condition_kind_mode))
  >> MATCH_ACCEPT_TAC sym_jnz_condition_kind_mode_o2
QED

Theorem sym_jnz_arranged_word_mode_o2:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  fn_shape_ok_at ShapeO2 fn /\ label_flow_mode_at ShapeO2 allow_own ctx /\
  inst.inst_opcode = JNZ /\ inst.inst_operands = [cond; Label ln; Label lz] /\
  ~is_label_operand cond /\ cond <> dead_stack_marker /\
  venom_asm_rel lo ps v mid /\ ps.ps_stack = tail ++ [cond] /\
  operand_val v lo cond = SOME w /\
  bridge_core lo code_ok (mid with as_stack := mid.as_stack ++ rest) ss /\
  sym_kinds_ok_at ShapeO2 cplan fn ret srest ps ss ==>
  ?stk. ss.sym_stack = Val w :: stk
Proof
  disch_then assume_tac >>
  rpt (qpat_x_assum `_ /\ _` (CONJUNCTS_THEN assume_tac)) >>
  `mid.as_stack = [w] ++ DROP 1 mid.as_stack` by
    (fs[codegenRelTheory.venom_asm_rel_def, codegenRelTheory.plan_stack_rel_def] >>
     qpat_x_assum `!i. i < LENGTH tail + 1 ==> _` (qspec_then `0` mp_tac) >>
     Cases_on `mid.as_stack` >> gvs[listTheory.REVERSE_APPEND]) >>
  `?sv st. ss.sym_stack = sv :: st /\ op_kind_ok_at ShapeO2 fn ret cond sv` by
    (gvs[sym_kinds_ok_at_def, sym_kinds_ok_for_def, listTheory.REVERSE_APPEND,
         listTheory.LIST_REL_CONS1]) >>
  `?u. sv = Val u` by (drule_all sym_jnz_condition_kind_mode_o2 >> simp[]) >>
  gvs[sval_conc_def] >>
  qpat_x_assum `mid.as_stack = _` SUBST_ALL_TAC >> gvs[]
QED

Theorem sym_jnz_arranged_word_mode_levels:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  fn_shape_ok_at lvl fn /\ label_flow_mode_at lvl allow_own ctx /\
  inst.inst_opcode = JNZ /\ inst.inst_operands = [cond; Label ln; Label lz] /\
  ~is_label_operand cond /\ cond <> dead_stack_marker /\
  venom_asm_rel lo ps v mid /\ ps.ps_stack = tail ++ [cond] /\
  operand_val v lo cond = SOME w /\
  bridge_core lo code_ok (mid with as_stack := mid.as_stack ++ rest) ss /\
  sym_kinds_ok_at lvl cplan fn ret srest ps ss ==>
  ?stk. ss.sym_stack = Val w :: stk
Proof
  Cases_on `lvl`
  >- (simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] sym_jnz_arranged_word_mode))
  >> MATCH_ACCEPT_TAC sym_jnz_arranged_word_mode_o2
QED
