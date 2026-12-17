Theory runtimeSymSrcGetterSource
Ancestors
  runtimeSymSrcGetterExpr runtimeSymSrcGetterReturn runtimeSymSrcInterfaces
  runtimeSymSrcExpressions runtimeSymSrcPrimitives ctorDeployDefs
  exprLowering runtimeSymSrcContextComplete runtimeSymSrcEmission venomInst context vyperAST
  runtimeSymSrcBuiltinBody runtimeSymSrcBinops runtimeSymSrcBlockEmission
  runtimeSymSrcLiteralEnv runtimeSymSrcContext runtimeSymSrcContextTyped
  supportedExprForms constSubstCorrect exprCallBounds vyperContext
  runtimeSymSrcArithmetic runtimeSymSrcBuiltinByteSimple runtimeSymSrcBuiltinMisc
  runtimeSymSrcBuiltinHash runtimeSymSrcBuiltinData runtimeSymSrcBuiltinStrings
  exprSimHypsDefs runtimeSymSrcGeneratorContracts exprCallbackContracts
  supportedGetterProps supportedExprs supportedProgram supportedExprTraverse constSubst
  compileVyper vyperGetter vyperTypeContract compileEnv stmtLowering stackPlanTypes list alist

Theorem runtime_sym_getter_stmts[local]:
  !tops nr ne kt vt gm gn args dflts ret gbody.
  getter nr ne kt vt = (gm,gn,args,dflts,ret,gbody) /\
  (!ce ty s v s'. runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
    compile_expr ce ty ne s = (v,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ runtime_sym_value v) /\
  (!b v info s op s'. ~is_label_operand b /\ ~is_label_operand v /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_abi_encode_to_buf b v info s = (op,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) ==>
  !ce ty s u s'. runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
    compile_stmts ce NoLoop ty gbody s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  rpt gen_tac >> simp[getter_def] >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  rpt gen_tac >> strip_tac >>
  irule runtime_sym_single_return_raw >>
  conj_tac >- first_assum ACCEPT_TAC >>
  goal_assum (drule_at (Pat `compile_stmts _ _ _ _ _ = _`)) >>
  simp[runtime_sym_loop_def] >>
  mp_tac runtime_sym_build_getter_expr >>
  disch_then (drule_at (Pat `build_getter _ _ _ _ = _`)) >>
  simp[] >> disch_tac >> qexists_tac `tops` >> simp[] >>
  rpt strip_tac >> first_x_assum drule_all >> simp[]
QED

Theorem runtime_sym_subst_getter[local]:
  getter nr ne kt vt = (gm,gn,args,dflts,ret,gbody) ==>
  getter nr (subst_consts_expr E ne) kt vt =
    (gm,gn,args,dflts,ret,subst_consts_stmts E gbody)
Proof
  simp[getter_def] >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  drule build_getter_subst >>
  disch_then (qspec_then `E` assume_tac) >>
  simp[subst_consts_stmt_def, subst_consts_expr_def]
QED

Theorem runtime_sym_subst_topname[local]:
  (!id e. ALOOKUP (module_consts_env tops []) id = SOME e ==>
    ~supported_expr_exists is_self_code e) /\
  supported_program tops /\ runtime_sym_env tops ce /\
  EVERY runtime_sym_inst (state_insts s) /\
  compile_expr ce ty
    (subst_consts_expr (module_consts_env tops []) (TopLevelName rt (NONE,id))) s =
      (v,s') ==>
  EVERY runtime_sym_inst (state_insts s') /\ runtime_sym_value v
Proof
  Cases_on `ALOOKUP (module_consts_env tops []) id` >>
  simp[subst_consts_expr_def]
  >- metis_tac[runtime_sym_getter_topname_raw] >>
  strip_tac >>
  drule_all supported_program_const_replacement >> strip_tac >>
  qpat_assum `!id e. ALOOKUP (module_consts_env tops []) id = SOME e ==> _`
    (drule_at (Pat `ALOOKUP _ _ = _`)) >>
  strip_tac >>
  qspec_then `tops` mp_tac runtime_sym_generators >>
  disch_then (mp_tac o cj 1 o MATCH_MP runtime_sym_expression_contracts) >>
  disch_then (qspecl_then [`ce`,`ty`,`x`] mp_tac) >>
  simp[runtime_sym_expr_contract_def, supported_expr_def] >>
  metis_tac[]
QED

Theorem runtime_sym_subst_getter_stmts[local]:
  (!id e. ALOOKUP (module_consts_env tops []) id = SOME e ==>
    ~supported_expr_exists is_self_code e) /\
  getter nr (TopLevelName rt (NONE,id)) kt vt = (gm,gn,args,dflts,ret,gbody) /\
  supported_program tops /\ runtime_sym_env tops ce /\
  (!b v info s op s'. ~is_label_operand b /\ ~is_label_operand v /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_abi_encode_to_buf b v info s = (op,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) /\
  EVERY runtime_sym_inst (state_insts s) /\
  compile_stmts ce NoLoop ty (subst_consts_stmts (module_consts_env tops []) gbody) s =
    (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> drule runtime_sym_subst_getter >>
  disch_then (qspec_then `module_consts_env tops []` assume_tac) >>
  qspecl_then
    [`tops`, `nr`,
     `subst_consts_expr (module_consts_env tops []) (TopLevelName rt (NONE,id))`,
     `kt`, `vt`, `gm`, `gn`, `args`, `dflts`, `ret`,
     `subst_consts_stmts (module_consts_env tops []) gbody`]
    mp_tac runtime_sym_getter_stmts >>
  asm_rewrite_tac[] >>
  impl_tac
  >- (rpt gen_tac >> strip_tac >> drule_all runtime_sym_subst_topname >> simp[]) >>
  disch_then (qspecl_then [`ce`, `ty`, `s`, `u`, `s'`] mp_tac) >>
  simp[]
QED

(* Substitute underneath the generated spine without recomputing its annotations. *)
Theorem runtime_sym_subst_getter_spine[local]:
  !args g.
  (!ce ty s v s'. runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
     compile_expr ce ty (subst_consts_expr E g) s = (v,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ runtime_sym_value v) ==>
  !ce ty s v s'. runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
     compile_expr ce ty (subst_consts_expr E (apply_getter_subscripts g args)) s = (v,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ runtime_sym_value v
Proof
  Induct >> simp[apply_getter_subscripts_def] >> gen_tac >> PairCases_on `h` >>
  simp[apply_getter_subscripts_def] >> gen_tac >> strip_tac >>
  qpat_assum `!a. _ ==> !ce ty s v s'. _`
    (qspec_then `Subscript (ArrayT_type (expr_type g)) g (Name h1 h0)` match_mp_tac) >>
  simp[subst_consts_expr_def] >>
  ho_match_mp_tac runtime_sym_getter_subscript_expr_raw >>
  simp[] >> metis_tac[runtime_sym_getter_name_raw]
QED

Theorem runtime_sym_public_getter_base_supported[local]:
  supported_program tops /\
  MEM (VariableDecl (Public nr) (Constant e (SOME g)) id ty slot) tops ==>
  supported_pure_expr tops g
Proof
  strip_tac >>
  `MEM g (public_constant_getter_bases tops)` by
    (simp[public_constant_getter_bases_def, MEM_FLAT, MEM_MAP] >>
     qexists `[g]` >> simp[] >>
     qexists `VariableDecl (Public nr) (Constant e (SOME g)) id ty slot` >> simp[]) >>
  fs[supported_program_def, EVERY_MEM]
QED

(* Raw compiler callbacks need only preserve the instruction and value invariant,
   even when substitution changes a source annotation. *)
Definition getter_safe_def:
  getter_safe P (m:'a compiler) <=>
    !s x s'. EVERY runtime_sym_inst (state_insts s) /\ m s = (x,s') ==>
      EVERY runtime_sym_inst (state_insts s') /\ P x
End

Theorem getter_safe_bind[local]:
  getter_safe P m /\ (!x. P x ==> getter_safe Q (k x)) ==>
  getter_safe Q (comp_bind m k)
Proof
  simp[getter_safe_def, comp_bind_def] >> strip_tac >> rpt gen_tac >>
  pairarg_tac >> simp[] >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qpat_assum `!x. P x ==> _` drule >>
  disch_then (drule_all_then ACCEPT_TAC)
QED

Theorem getter_safe_return[local]:
  P x ==> getter_safe P (\s. (x,s))
Proof
  simp[getter_safe_def]
QED

Theorem getter_safe_let[local]:
  (?P. getter_safe P m /\ (!x. P x ==> getter_safe Q (\s. k (x,s)))) ==>
  getter_safe Q (\s. k (m s))
Proof
  simp[getter_safe_def] >> strip_tac >> rpt gen_tac >>
  Cases_on `m s` >> simp[] >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qpat_assum `!x. P x ==> _` drule >>
  disch_then (drule_all_then ACCEPT_TAC)
QED

Theorem getter_safe_lower_value[local]:
  runtime_sym_env tops ce /\ getter_safe runtime_sym_value (cfn ce ty e) ==>
  getter_safe (\op. ~is_label_operand op) (lower_value cfn ce ty e)
Proof
  simp[lower_value_def] >> strip_tac >> irule getter_safe_bind >>
  qexists_tac `runtime_sym_value` >> simp[] >>
  simp[getter_safe_def] >> metis_tac[runtime_sym_unwrap_value]
QED

Theorem getter_safe_fresh_label[local]:
  getter_safe runtime_sym_label (fresh_label suffix)
Proof
  simp[getter_safe_def] >> metis_tac[runtime_sym_fresh_label]
QED

Theorem getter_safe_fresh_var[local]:
  getter_safe (\_. T) fresh_var
Proof
  simp[getter_safe_def] >> metis_tac[runtime_sym_fresh_var]
QED

Theorem getter_safe_new_block[local]:
  getter_safe (\_. T) (new_block lbl)
Proof
  simp[getter_safe_def] >> metis_tac[runtime_sym_new_block, pairTheory.SND]
QED

Theorem getter_safe_jump[local]:
  runtime_sym_label lbl ==> getter_safe (\_. T) (emit_inst JMP [Label lbl] [])
Proof
  simp[getter_safe_def] >> metis_tac[runtime_sym_jump]
QED

Theorem getter_safe_jnz[local]:
  ~is_label_operand op /\ runtime_sym_label l /\ runtime_sym_label r ==>
  getter_safe (\_. T) (emit_inst JNZ [op;Label l;Label r] [])
Proof
  simp[getter_safe_def] >> metis_tac[runtime_sym_jnz]
QED

Theorem getter_safe_assign[local]:
  ~is_label_operand op ==> getter_safe (\_. T) (emit_inst ASSIGN [op] [v])
Proof
  simp[getter_safe_def] >> rpt strip_tac >>
  drule_at (Pat `emit_inst _ _ _ _ = _`) runtime_sym_emit_inst >>
  simp[runtime_sym_inst_def, mk_inst_def] >> metis_tac[runtime_sym_nonlabel_reserved]
QED

Theorem getter_safe_ifexp_arm[local]:
  runtime_sym_env tops ce /\ runtime_sym_value v ==>
  getter_safe (\op. ~is_label_operand op) (compile_ifexp_arm ce rt at v)
Proof
  simp[getter_safe_def] >> metis_tac[runtime_sym_ifexp_arm]
QED

fun getter_let_tac pred stage =
  ho_match_mp_tac getter_safe_let >> qexists_tac pred >>
  conj_tac >- (simp[SF ETA_ss] >> stage) >> BETA_TAC >> simp[SF ETA_ss];

Theorem getter_safe_ifexp_raw[local]:
  runtime_sym_env tops ce /\
  getter_safe runtime_sym_value (cfn ce (BaseT BoolT) c) /\
  getter_safe runtime_sym_value (cfn ce ty a) /\
  getter_safe runtime_sym_value (cfn ce ty b) ==>
  getter_safe runtime_sym_value (compile_expr_body cfn bfn tfn ce ty (IfExp rt c a b))
Proof
  strip_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  assume_tac (GEN_ALL runtimeSymSrcExprBodyTheory.runtime_sym_ifexp_refs) >>
  `!xs ys. EVERY (\op. ~is_label_operand op) ys ==>
    getter_safe (\_. T) (merge_else_edge xs ys)` by
    (Induct >> Cases_on `ys` >> simp[merge_else_edge_def,
       SRULE [fragFuelTheory.comp_return_eta] (Q.INST [`P` |-> `\_. T`] getter_safe_return)] >>
     rpt strip_tac >> irule getter_safe_bind >> qexists_tac `\_. T` >> conj_tac
     >~ [`getter_safe _ (if _ then _ else _)`] >-
      (IF_CASES_TAC >- simp[getter_safe_def, comp_return_def] >>
       irule getter_safe_bind >> qexists_tac `\_. T` >> simp[getter_safe_fresh_var] >>
       gen_tac >> simp[comp_ignore_bind_def] >>
       irule getter_safe_bind >> qexists_tac `\_. T` >>
       simp[getter_safe_assign, SRULE [fragFuelTheory.comp_return_eta]
         (Q.INST [`P` |-> `\_. T`] getter_safe_return)]) >>
     gen_tac >> BETA_TAC >> simp[] >> irule getter_safe_bind >> qexists_tac `\_. T` >>
     simp[SRULE [fragFuelTheory.comp_return_eta]
       (Q.INST [`P` |-> `\_. T`] getter_safe_return)]) >>
  `!vs xs. EVERY (\op. ~is_label_operand op) xs ==>
    getter_safe (\_. T) (merge_then_edge vs xs)` by
    (Induct >> Cases_on `xs` >> simp[merge_then_edge_def,
       SRULE [fragFuelTheory.comp_return_eta] (Q.INST [`P` |-> `\_. T`] getter_safe_return)] >>
     rpt strip_tac >> rename1 `merge_then_edge (slot::vs) (op::xs)` >>
     Cases_on `slot` >> simp[merge_then_edge_def, comp_ignore_bind_def] >>
     irule getter_safe_bind >> qexists_tac `\_. T` >> simp[getter_safe_assign]) >>
  assume_tac runtimeSymSrcExprBodyTheory.runtime_sym_result_refs >>
  simp[compile_expr_body_def, expr_type_def] >>
  getter_let_tac `\op. ~is_label_operand op`
    (irule getter_safe_lower_value >> metis_tac[]) >> rpt strip_tac >>
  getter_let_tac `\_. T` (irule getter_safe_fresh_var) >> rpt strip_tac >>
  ntac 3 (getter_let_tac `runtime_sym_label` (irule getter_safe_fresh_label) >>
          rpt strip_tac) >>
  getter_let_tac `\_. T` (irule getter_safe_jnz >> simp[]) >> rpt strip_tac >>
  let
    val arm_tac =
      getter_let_tac `\_. T` (irule getter_safe_new_block) >> rpt strip_tac >>
      getter_let_tac `runtime_sym_value` (first_assum ACCEPT_TAC) >> rpt strip_tac >>
      getter_let_tac `\op. ~is_label_operand op`
        (irule getter_safe_ifexp_arm >> metis_tac[]) >> rpt strip_tac >>
      getter_let_tac `\_. T` (irule getter_safe_assign >> simp[]) >> rpt strip_tac
    val jump_tac =
      getter_let_tac `\_. T` (irule getter_safe_jump >> simp[]) >> rpt strip_tac
  in
    arm_tac >>
    getter_let_tac `runtime_sym_label`
      (IF_CASES_TAC >- (irule (SRULE [fragFuelTheory.comp_return_eta] getter_safe_return) >>
                        simp[]) >>
       irule getter_safe_fresh_label) >>
    rpt strip_tac >> jump_tac >> arm_tac >>
    getter_let_tac `\_. T` (simp[]) >> rpt strip_tac >> jump_tac
  end >>
  getter_let_tac `\_. T`
    (IF_CASES_TAC >- simp[getter_safe_def, comp_return_def] >>
     simp[comp_ignore_bind_def] >>
     irule getter_safe_bind >> qexists_tac `\_. T` >>
     simp[getter_safe_new_block] >>
     irule getter_safe_bind >> qexists_tac `\_. T` >>
     simp[emitHelperTheory.emit_void_def,
          SRULE [emitHelperTheory.emit_inst_def] getter_safe_jump]) >>
  rpt strip_tac >>
  getter_let_tac `\_. T` (irule getter_safe_new_block) >> rpt strip_tac >>
  Cases_on `is_word_type rt` >> simp[] >>
  irule getter_safe_return >> simp[runtime_sym_value_def, mk_ptr_def, is_label_operand_def]
QED

Theorem getter_safe_invalid[local]:
  getter_safe runtime_sym_value (invalid_expr_call ty)
Proof
  simp[getter_safe_def, invalid_expr_call_def] >> rpt gen_tac >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[runtime_sym_value_def,is_label_operand_def] >>
  drule_at (Pat `emit_inst _ _ _ _ = _`) runtime_sym_emit_inst >>
  simp[runtime_sym_inst_def,mk_inst_def]
QED

Theorem getter_safe_child_callback[local]:
  getter_safe runtime_sym_value (cfn ce ty e) ==>
  getter_safe runtime_sym_value (expr_child_callback n cfn ce ty e)
Proof
  Cases_on `cenv_defaults_size ce + expr_size e < n` >>
  simp[getter_safe_def,expr_child_callback_def] >>
  simp[GSYM getter_safe_def, getter_safe_invalid, SF ETA_ss]
QED

Theorem getter_safe_attribute_raw[local]:
  getter_safe runtime_sym_value (cfn ce ty be) ==>
  getter_safe runtime_sym_value (compile_attribute cfn ce rt ty be fld)
Proof
  strip_tac >> simp[compile_attribute_def] >>
  irule getter_safe_bind >> qexists_tac `runtime_sym_value` >> simp[] >>
  rpt strip_tac >> irule getter_safe_bind >>
  qexists_tac `\op. ~is_label_operand op` >>
  simp[getter_safe_def, comp_return_def, runtime_sym_value_def, mk_ptr_def] >>
  drule runtime_sym_value_operand >> strip_tac >>
  rpt strip_tac
  >~ [`EVERY _ (vv_refs _)`] >- (Cases_on `x` >> fs[runtime_sym_value_def, vv_refs_def]) >>
  drule_at (Pat `emit_op _ _ _ = _`) runtime_sym_emit_op >>
  simp[is_label_operand_def]
QED

Theorem getter_safe_emit_nonlabels[local]:
  opc <> CODESIZE /\ opc <> CODECOPY /\ EVERY (\op. ~is_label_operand op) ops ==>
  getter_safe (\op. ~is_label_operand op) (emit_op opc ops)
Proof
  simp[getter_safe_def] >> metis_tac[runtime_sym_emit_op]
QED

Theorem getter_safe_struct_fields[local]:
  !fields off. runtime_sym_env tops ce /\ ~is_label_operand buf /\
  (!e t. MEM e (MAP SND fields) ==> getter_safe runtime_sym_value (cfn ce t e)) ==>
  getter_safe (\op. ~is_label_operand op) (compile_struct_lit cfn ce ty fields buf off)
Proof
  Induct
  >- simp[compile_struct_lit_def, getter_safe_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> strip_tac >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once compile_struct_lit_def, comp_bind_def, comp_ignore_bind_def] >>
  getter_let_tac `runtime_sym_value` (simp[]) >> rpt strip_tac >>
  getter_let_tac `\op. ~is_label_operand op`
    (irule getter_safe_emit_nonlabels >> simp[is_label_operand_def]) >> rpt strip_tac >>
  getter_let_tac `\op. ~is_label_operand op`
    (simp[getter_safe_def] >> metis_tac[runtime_sym_unwrap_value]) >> rpt strip_tac >>
  getter_let_tac `\_. T`
    (simp[getter_safe_def] >> metis_tac[runtime_sym_store_memory]) >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem getter_safe_struct_lit_raw[local]:
  runtime_sym_env tops ce /\
  (!e t. MEM e (MAP SND fields) ==> getter_safe runtime_sym_value (cfn ce t e)) ==>
  getter_safe runtime_sym_value (compile_expr_body cfn bfn tfn ce ty (StructLit rt ns fields))
Proof
  strip_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def] >>
  getter_let_tac `\buf. ~is_label_operand buf.buf_operand`
    (simp[getter_safe_def] >> metis_tac[runtime_sym_alloc_buffer]) >> rpt strip_tac >>
  getter_let_tac `\op. ~is_label_operand op`
    (irule getter_safe_struct_fields >> simp[] >> metis_tac[]) >>
  simp[getter_safe_def, runtime_sym_value_def, base_ptr_def]
QED

Theorem getter_safe_stack[local]:
  getter_safe (\op. ~is_label_operand op) m ==>
  getter_safe runtime_sym_value (\s. as_stack_val rt (m s))
Proof
  simp[getter_safe_def] >> strip_tac >> rpt gen_tac >>
  Cases_on `m s` >> simp[as_stack_val_def] >> strip_tac >> gvs[runtime_sym_value_def] >>
  first_x_assum (drule_all_then ACCEPT_TAC)
QED

Theorem getter_safe_ptr[local]:
  getter_safe (\op. ~is_label_operand op) m ==>
  getter_safe runtime_sym_value (\s. as_ptr_val rt loc (m s))
Proof
  simp[getter_safe_def] >> strip_tac >> rpt gen_tac >>
  Cases_on `m s` >> simp[as_ptr_val_def] >> strip_tac >>
  gvs[runtime_sym_value_def,mk_ptr_def] >> first_x_assum (drule_all_then ACCEPT_TAC)
QED

Theorem getter_safe_void_nonlabels[local]:
  opc <> CODESIZE /\ opc <> CODECOPY /\ EVERY (\op. ~is_label_operand op) ops ==>
  getter_safe (\_. T) (emit_void opc ops)
Proof
  simp[getter_safe_def] >> metis_tac[runtime_sym_emit_void_result]
QED

val getter_store_field_tac =
  getter_let_tac `runtime_sym_value` (simp[]) >> rpt strip_tac >>
  getter_let_tac `\op. ~is_label_operand op`
    (irule getter_safe_emit_nonlabels >> simp[is_label_operand_def]) >> rpt strip_tac >>
  getter_let_tac `\op. ~is_label_operand op`
    (simp[getter_safe_def] >> metis_tac[runtime_sym_unwrap_value]) >> rpt strip_tac >>
  getter_let_tac `\_. T`
    (simp[getter_safe_def] >> metis_tac[runtime_sym_store_memory]) >> rpt strip_tac;

Theorem getter_safe_make_tuple[local]:
  !es tys off. runtime_sym_env tops ce /\ ~is_label_operand buf /\
  (!e t. MEM e es ==> getter_safe runtime_sym_value (cfn ce t e)) ==>
  getter_safe (\op. ~is_label_operand op) (compile_make_tuple cfn ce es tys buf off)
Proof
  Induct >- simp[compile_make_tuple_def, getter_safe_def, comp_return_def] >>
  gen_tac >> Cases >- simp[compile_make_tuple_def, getter_safe_def, comp_return_def] >>
  rpt gen_tac >> strip_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once compile_make_tuple_def, comp_bind_def, comp_ignore_bind_def] >> getter_store_field_tac >>
  first_x_assum irule >> simp[]
QED

Theorem getter_safe_make_array_elems[local]:
  !es off. runtime_sym_env tops ce /\ ~is_label_operand buf /\
  (!e t. MEM e es ==> getter_safe runtime_sym_value (cfn ce t e)) ==>
  getter_safe (\op. ~is_label_operand op) (compile_make_array_elems cfn ce es el stride lw buf off)
Proof
  Induct >- simp[compile_make_array_elems_def, getter_safe_def, comp_return_def] >>
  rpt gen_tac >> strip_tac >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once compile_make_array_elems_def, comp_bind_def, comp_ignore_bind_def] >>
  getter_store_field_tac >> first_x_assum irule >> simp[]
QED

Theorem getter_safe_make_array[local]:
  runtime_sym_env tops ce /\ ~is_label_operand buf /\
  (!e t. MEM e es ==> getter_safe runtime_sym_value (cfn ce t e)) ==>
  getter_safe (\op. ~is_label_operand op) (compile_make_array cfn ce es el stride lw buf)
Proof
  strip_tac >> simp[compile_make_array_def,comp_ignore_bind_def] >>
  irule getter_safe_bind >> qexists_tac `\_. T` >>
  conj_tac >- (simp[] >> irule getter_safe_make_array_elems >> metis_tac[]) >>
  Cases_on `lw` >> simp[]
  >- (irule getter_safe_void_nonlabels >> simp[is_label_operand_def]) >>
  simp[getter_safe_def,comp_return_def]
QED

Theorem getter_safe_constant_make_array[local]:
  runtime_sym_env tops ce /\
  (!e t. MEM e es ==> getter_safe runtime_sym_value (cfn ce t e)) ==>
  getter_safe runtime_sym_value (compile_builtin_dispatch_body cfn ce rt ty (MakeArray el bd) es)
Proof
  strip_tac >> Cases_on `el` >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def] >>
  getter_let_tac `\buf. ~is_label_operand buf.buf_operand`
    (simp[getter_safe_def] >> metis_tac[runtime_sym_alloc_buffer]) >> rpt strip_tac >>
  irule getter_safe_ptr >>
  FIRST [irule getter_safe_make_tuple, irule getter_safe_make_array] >> metis_tac[]
QED

Theorem getter_safe_constant_builtin_simple[local]:
  constant_builtin bi /\ (!op. bi <> Bop op) /\ (!el bd. bi <> MakeArray el bd) /\
  builtin_args_length_ok bi (LENGTH es) /\ runtime_sym_env tops ce /\
  (!e t. MEM e es ==> getter_safe runtime_sym_value (cfn ce t e)) ==>
  getter_safe runtime_sym_value (compile_builtin_dispatch_body cfn ce rt ty bi es)
Proof
  strip_tac >>
  `!e t. MEM e es ==> getter_safe (\op. ~is_label_operand op) (lower_value cfn ce t e)` by
    (rpt strip_tac >> irule getter_safe_lower_value >> metis_tac[]) >>
  Cases_on `bi` >> gvs[constant_builtin_def,builtin_args_length_ok_def]
  >~ [`Acc a`] >- (Cases_on `a` >> gvs[constant_builtin_def] >> suspend "address")
  >~ [`Len`] >- suspend "length"
  >~ [`MethodId`] >- suspend "method_id"
  >~ [`Keccak256`] >- suspend "keccak"
  >~ [`Sha256`] >- suspend "sha"
  >~ [`NamedConst`] >- suspend "named"
  >> suspend "straight"
QED

Resume getter_safe_constant_builtin_simple[straight]:
  markerLib.RESUME_TAC >>
  `MEM (HD es) es` by (Cases_on `es` >> fs[]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >> simp[compile_builtin_dispatch_body_def] >>
  rpt (getter_let_tac `\op. ~is_label_operand op`
         (first_assum irule >> simp[EL_MEM]) >>
       rpt strip_tac) >>
  TRY (qmatch_goalsub_abbrev_tac `if test then _ else _` >> Cases_on `test` >> simp[]) >>
  FIRST [irule getter_safe_stack, irule getter_safe_ptr] >>
  simp[getter_safe_def] >> rpt gen_tac >> strip_tac >>
  FIRST (map (fn th => drule_at (Pat `_ = (_,_)`) th >> simp[]) [
    runtime_sym_neg,runtime_sym_builtin_abs,runtime_sym_invert,runtime_sym_emit_op,
    runtime_sym_uint2str,runtime_sym_as_wei_value_int,runtime_sym_as_wei_value_decimal,
    runtime_sym_floor,runtime_sym_ceil,runtime_sym_addmod,runtime_sym_mulmod,runtime_sym_pow_mod256]) >>
  metis_tac[]
QED

Resume getter_safe_constant_builtin_simple[address]:
  `MEM (HD es) es` by (Cases_on `es` >> fs[]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def,compile_acc_def] >>
  irule getter_safe_stack >> simp[]
QED

Resume getter_safe_constant_builtin_simple[length]:
  `MEM (HD es) es` by (Cases_on `es` >> fs[]) >>
  `!op. ce.ce_imm_alloca = SOME op ==> ~is_label_operand op` by fs[runtime_sym_env_def] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >> simp[compile_builtin_dispatch_body_def] >>
  getter_let_tac `runtime_sym_value` (simp[]) >> rpt strip_tac >>
  irule getter_safe_stack >> simp[getter_safe_def] >> rpt gen_tac >> strip_tac >>
  imp_res_tac runtime_sym_value_operand >> drule_all runtime_sym_builtin_len >> simp[]
QED

Resume getter_safe_constant_builtin_simple[named]:
  `MEM (HD es) es` by (Cases_on `es` >> fs[]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >> simp[compile_builtin_dispatch_body_def] >>
  getter_let_tac `\op. ~is_label_operand op` (simp[]) >> rpt strip_tac >>
  Cases_on `is_word_type rt` >> Cases_on `x` >>
  gvs[getter_safe_def,as_stack_val_def,as_ptr_val_def,runtime_sym_value_def,mk_ptr_def,is_label_operand_def]
QED

fun getter_hash_tac laws =
  `MEM (HD es) es` by (Cases_on `es` >> fs[]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >> simp[compile_builtin_dispatch_body_def] >>
  Cases_on `is_bytestring_type (expr_type (HD es))` >> simp[] >>
  rpt (CASE_TAC >> simp[]) >>
  getter_let_tac `\op. ~is_label_operand op` (simp[]) >> rpt strip_tac >>
  irule getter_safe_stack >> simp[getter_safe_def] >> rpt gen_tac >> strip_tac >>
  FIRST (map (fn th => drule_at (Pat `_ = (_,_)`) th >> simp[]) laws)

Resume getter_safe_constant_builtin_simple[keccak]:
  getter_hash_tac [runtime_sym_keccak256_bytes,runtime_sym_keccak256_bytesm,runtime_sym_keccak256_word]
QED

Resume getter_safe_constant_builtin_simple[sha]:
  getter_hash_tac [runtime_sym_sha256_bytes,runtime_sym_sha256_bytesm,runtime_sym_sha256_word]
QED

Resume getter_safe_constant_builtin_simple[method_id]:
  `MEM (HD es) es` by (Cases_on `es` >> fs[]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >> simp[compile_builtin_dispatch_body_def] >>
  Cases_on `method_id_literal (HD es)` >> simp[]
  >- (getter_let_tac `\op. ~is_label_operand op` (simp[]) >> rpt strip_tac >>
      Cases_on `rt = BaseT (BytesT (Fixed 4))` >> simp[] >>
      FIRST [irule getter_safe_stack, irule getter_safe_ptr] >>
      simp[getter_safe_def] >> rpt gen_tac >> strip_tac >>
      drule_at (Pat `_ = (_,_)`) runtime_sym_method_id_runtime >> simp[]) >>
  simp[getter_safe_def] >> metis_tac[runtime_sym_literal_vv]
QED

Finalise getter_safe_constant_builtin_simple[local]

Theorem getter_safe_multi_exprs[local]:
  !es. runtime_sym_env tops ce /\
    (!e t. MEM e es ==> getter_safe runtime_sym_value (cfn ce t e)) ==>
    getter_safe (EVERY (\op. ~is_label_operand op)) (compile_multi_exprs cfn ce es)
Proof
  Induct >- simp[compile_multi_exprs_def,getter_safe_def,comp_return_def] >>
  rpt gen_tac >> strip_tac >>
  `getter_safe runtime_sym_value (cfn ce (expr_type h) h)` by (first_assum irule >> simp[]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once compile_multi_exprs_def,comp_bind_def,comp_return_def] >>
  getter_let_tac `\op. ~is_label_operand op`
    (irule getter_safe_lower_value >> metis_tac[]) >> rpt strip_tac >>
  getter_let_tac `EVERY (\op. ~is_label_operand op)` (first_x_assum irule >> simp[]) >>
  simp[getter_safe_def]
QED

val getter_nonlabel_let_tac =
  getter_let_tac `\op. ~is_label_operand op`
    (irule getter_safe_emit_nonlabels >> simp[is_label_operand_def]);

Theorem getter_safe_membership_eqs[local]:
  !es. ~is_label_operand needle /\ EVERY (\op. ~is_label_operand op) es ==>
    getter_safe (EVERY (\op. ~is_label_operand op)) (emit_membership_eqs needle es)
Proof
  Induct >- simp[emit_membership_eqs_def,getter_safe_def,comp_return_def] >>
  rpt gen_tac >> simp[] >> strip_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once emit_membership_eqs_def,comp_bind_def,comp_return_def] >>
  getter_nonlabel_let_tac >> rpt strip_tac >>
  getter_let_tac `EVERY (\op. ~is_label_operand op)` (first_x_assum irule >> gvs[]) >>
  simp[getter_safe_def]
QED

Theorem getter_safe_membership_fold[local]:
  !es acc. EVERY (\op. ~is_label_operand op) es /\ ~is_label_operand acc ==>
    getter_safe (\op. ~is_label_operand op) (fold_membership_or acc es) /\
    getter_safe (\op. ~is_label_operand op) (fold_membership_and acc es)
Proof
  Induct >- simp[fold_membership_or_def,fold_membership_and_def,getter_safe_def,comp_return_def] >>
  rpt gen_tac >> simp[] >> strip_tac >> conj_tac >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[Once fold_membership_or_def,Once fold_membership_and_def,comp_bind_def] >>
  rpt (getter_nonlabel_let_tac >> rpt strip_tac) >>
  first_x_assum (drule_then match_mp_tac) >> simp[]
QED

Theorem getter_safe_list_membership[local]:
  ~is_label_operand needle /\ EVERY (\op. ~is_label_operand op) es ==>
  getter_safe (\op. ~is_label_operand op)
    (if is_in then compile_list_membership_in needle es else compile_list_membership_notin needle es)
Proof
  strip_tac >> Cases_on `is_in` >> simp[] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_list_membership_in_def,compile_list_membership_notin_def,comp_bind_def] >>
  getter_let_tac `EVERY (\op. ~is_label_operand op)` (irule getter_safe_membership_eqs >> simp[]) >>
  rpt strip_tac >> Cases_on `x` >> gvs[] >>
  simp[getter_safe_membership_fold, SF ETA_ss] >>
  TRY (simp[getter_safe_def,comp_return_def,is_label_operand_def] >> NO_TAC) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >> simp[comp_bind_def] >>
  getter_nonlabel_let_tac >> simp[getter_safe_membership_fold, SF ETA_ss]
QED

Theorem getter_safe_membership_bound[local]:
  ~is_label_operand len ==>
  getter_safe (\_. T)
    (case bound of SOME cap => do inv <- emit_op GT [len; Lit (n2w cap)];
                                  valid <- emit_op ISZERO [inv];
                                  emit_inst ASSERT [valid] [] od
                   | NONE => return ())
Proof
  strip_tac >> Cases_on `bound` >> simp[getter_safe_def,comp_return_def] >>
  simp[comp_bind_def] >> rpt (pairarg_tac >> simp[]) >>
  rpt gen_tac >> rpt (pairarg_tac >> simp[]) >> strip_tac >>
  qpat_assum `emit_op GT _ _ = _` (mp_then Any mp_tac runtime_sym_emit_op_result) >>
  simp[is_label_operand_def] >> strip_tac >>
  qpat_assum `emit_op ISZERO _ _ = _` (mp_then Any mp_tac runtime_sym_emit_op_result) >>
  simp[] >> strip_tac >>
  qpat_assum `emit_inst ASSERT _ _ _ = _` (mp_then Any mp_tac runtime_sym_emit_inst) >>
  simp[] >> disch_then irule >> qexists_tac `0` >> irule runtime_sym_labeled_inst >> simp[]
QED

Theorem getter_safe_membership_offset[local]:
  ~is_label_operand off ==>
  getter_safe (\op. ~is_label_operand op)
    (if offset_base > 0 then emit_op ADD [Lit (n2w offset_base); off] else return off)
Proof
  strip_tac >> Cases_on `offset_base > 0` >> simp[getter_safe_def,comp_return_def] >>
  rpt gen_tac >> strip_tac >> drule_at (Pat `emit_op _ _ _ = _`) runtime_sym_emit_op >>
  simp[is_label_operand_def]
QED

Theorem getter_safe_array_membership_loop[local]:
  (!p. ~is_label_operand p ==> getter_safe (\op. ~is_label_operand op) (loader p)) /\
  ~is_label_operand needle /\ ~is_label_operand arr /\ ~is_label_operand len ==>
  getter_safe (\op. ~is_label_operand op)
    (compile_array_membership_loop needle arr len stride off loader bound is_in)
Proof
  strip_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_array_membership_loop_def,comp_bind_def,comp_ignore_bind_def] >>
  getter_let_tac `\_. T` (irule getter_safe_fresh_var) >> rpt strip_tac >>
  ntac 6 (getter_let_tac `runtime_sym_label` (irule getter_safe_fresh_label) >>
          rpt strip_tac) >>
  getter_let_tac `\_. T` (simp[getter_safe_jump]) >> rpt strip_tac >>
  getter_let_tac `\_. T` (irule getter_safe_new_block) >> rpt strip_tac >>
  getter_let_tac `\_. T` (irule getter_safe_fresh_var) >> rpt strip_tac >>
  ntac 2 (getter_let_tac `\_. T` (simp[getter_safe_assign,is_label_operand_def]) >>
          rpt strip_tac) >>
  getter_let_tac `\_. T` (simp[getter_safe_membership_bound]) >> rpt strip_tac >>
  getter_let_tac `\_. T` (simp[getter_safe_jump]) >> rpt strip_tac >>
  getter_let_tac `\_. T` (irule getter_safe_new_block) >> rpt strip_tac >>
  getter_nonlabel_let_tac >> rpt strip_tac >>
  getter_let_tac `\_. T` (simp[getter_safe_jnz]) >> rpt strip_tac >>
  getter_let_tac `\_. T` (irule getter_safe_new_block) >> rpt strip_tac >>
  getter_nonlabel_let_tac >> rpt strip_tac >>
  getter_let_tac `\op. ~is_label_operand op`
    (simp[getter_safe_membership_offset]) >> rpt strip_tac >>
  getter_nonlabel_let_tac >> rpt strip_tac >>
  getter_let_tac `\op. ~is_label_operand op`
    (qpat_assum `!p. ~is_label_operand p ==> getter_safe _ (loader p)` irule >>
     simp[]) >> rpt strip_tac >>
  getter_nonlabel_let_tac >> rpt strip_tac >>
  getter_let_tac `\_. T` (simp[getter_safe_jnz]) >> rpt strip_tac >>
  getter_let_tac `\_. T` (irule getter_safe_new_block) >> rpt strip_tac >>
  getter_let_tac `\_. T` (simp[getter_safe_assign,is_label_operand_def]) >> rpt strip_tac >>
  getter_let_tac `\_. T` (simp[getter_safe_jump]) >> rpt strip_tac >>
  getter_let_tac `\_. T` (irule getter_safe_new_block) >> rpt strip_tac >>
  getter_nonlabel_let_tac >> rpt strip_tac >>
  getter_let_tac `\_. T` (simp[getter_safe_assign]) >> rpt strip_tac >>
  getter_let_tac `\_. T` (simp[getter_safe_jump]) >> rpt strip_tac >>
  getter_let_tac `\_. T` (irule getter_safe_new_block) >> rpt strip_tac >>
  Cases_on `is_in` >> simp[]
  >- simp[getter_safe_def,comp_return_def,is_label_operand_def] >>
  simp[SF ETA_ss] >> irule getter_safe_emit_nonlabels >> simp[is_label_operand_def]
QED

Theorem getter_safe_var_array_membership[local]:
  runtime_sym_env tops ce /\ ~is_label_operand needle /\ runtime_sym_value av ==>
  getter_safe (\op. ~is_label_operand op) (compile_var_array_membership ce needle av rt is_in)
Proof
  strip_tac >>
  `~is_label_operand (vv_operand av)` by fs[runtime_sym_value_operand] >>
  `!op. ce.ce_imm_alloca = SOME op ==> ~is_label_operand op` by fs[runtime_sym_env_def] >>
  `!loc p. ~is_label_operand p ==>
     getter_safe (\op. ~is_label_operand op) (compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc p)` by
    (simp[getter_safe_def] >> metis_tac[runtime_sym_ptr_load]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  namedCases_on `rt` ["base", "tys", "element bnd", "sid", "fid", ""] >>
  TRY (Cases_on `bnd`) >> simp[compile_var_array_membership_def,comp_bind_def] >>
  getter_let_tac `\op. ~is_label_operand op`
    (simp[getter_safe_def,comp_return_def,is_label_operand_def] >> metis_tac[runtime_sym_ptr_load]) >>
  rpt strip_tac >> simp[SF ETA_ss] >> irule getter_safe_array_membership_loop >> simp[]
QED

Theorem getter_safe_hash_arg[local]:
  getter_safe (\op. ~is_label_operand op) (lower_value cfn ce ety e) ==>
  getter_safe (\op. ~is_label_operand op)
    (\s. case bytestring_literal_hash e of
             SOME h => (Lit h,s)
           | NONE => (\(p,s'). compile_bytestring_hash p s') (lower_value cfn ce ety e s))
Proof
  strip_tac >> Cases_on `bytestring_literal_hash e` >> simp[]
  >- (getter_let_tac `\op. ~is_label_operand op` (simp[]) >> rpt strip_tac >>
      CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
      simp[compile_bytestring_hash_def,comp_bind_def] >>
      rpt (getter_nonlabel_let_tac >> rpt strip_tac) >> simp[SF ETA_ss] >>
      irule getter_safe_emit_nonlabels >> simp[]) >>
  simp[getter_safe_def,is_label_operand_def]
QED

Theorem getter_safe_bop[local]:
  runtime_sym_env tops ce /\
  (!e t. MEM e [a;b] ==> getter_safe runtime_sym_value (cfn ce t e)) /\
  (!ann el bd es e t. b = Builtin ann (MakeArray el bd) es /\ MEM e es ==>
                       getter_safe runtime_sym_value (cfn ce t e)) ==>
  getter_safe runtime_sym_value (compile_builtin_dispatch_body cfn ce rt ty (Bop bop) [a;b])
Proof
  strip_tac >>
  `!e t. MEM e [a;b] ==> getter_safe (\op. ~is_label_operand op) (lower_value cfn ce t e)` by
    (rpt gen_tac >> strip_tac >> irule getter_safe_lower_value >>
     reverse conj_tac >- (qexists_tac `tops` >> simp[]) >>
     qpat_assum `!x t. MEM x [a;b] ==> _` irule >> simp[]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >> simp[compile_builtin_dispatch_body_def] >>
  Cases_on `(bop = In \/ bop = NotIn) /\ is_ArrayT (expr_type b)` >> simp[]
  >- suspend "membership" >>
  Cases_on `is_bytestring_type (expr_type a) /\ (bop = Eq \/ bop = NotEq)` >> simp[]
  >- suspend "bytes" >>
  ntac 2 (getter_let_tac `\op. ~is_label_operand op` (simp[]) >> rpt strip_tac) >>
  irule getter_safe_stack >> simp[getter_safe_def] >> metis_tac[runtime_sym_binop]
QED

Resume getter_safe_bop[bytes]:
  ntac 2 (getter_let_tac `\op. ~is_label_operand op`
    (irule (SIMP_RULE (srw_ss()) [SF ETA_ss] getter_safe_hash_arg) >> simp[]) >> rpt strip_tac) >>
  Cases_on `bop = Eq` >> simp[]
  >- (irule getter_safe_stack >> irule getter_safe_emit_nonlabels >> simp[]) >>
  getter_nonlabel_let_tac >> rpt strip_tac >>
  irule getter_safe_stack >> irule getter_safe_emit_nonlabels >> simp[]
QED

Resume getter_safe_bop[membership]:
  getter_let_tac `\op. ~is_label_operand op` (simp[]) >> rpt strip_tac >>
  namedCases_on `b` ["rtb n", "rtb ns", "rtb ns fld", "rtb c a1 a2",
    "rtb lit", "rtb sid fs", "rtb base key", "rtb base fld", "rtb bi es",
    "rtb tb tgt es", "rtb ptr", "rtb target es df"] >> gs[] >>
  TRY (Cases_on `bi` >> gs[])
  >>~- ([`compile_multi_exprs _ _ _ _`],
      getter_let_tac `EVERY (\op. ~is_label_operand op)`
        (irule getter_safe_multi_exprs >> metis_tac[]) >> rpt strip_tac >>
      Cases_on `bop = In` >> simp[] >> irule getter_safe_stack >>
      metis_tac[Q.INST [`is_in` |-> `T`] getter_safe_list_membership,
                Q.INST [`is_in` |-> `F`] getter_safe_list_membership]) >>
  getter_let_tac `runtime_sym_value` (simp[]) >> rpt strip_tac >>
  irule getter_safe_stack >> irule getter_safe_var_array_membership >> metis_tac[]
QED

Finalise getter_safe_bop[local]

(* Membership may compile the elements of a substituted literal directly. *)
Theorem getter_subst_array_origins[local]:
  subst_consts_expr E e = Builtin ann (MakeArray el bd) es ==>
  (?raw. e = Builtin ann (MakeArray el bd) raw /\ es = MAP (subst_consts_expr E) raw) \/
  (?ty id. e = TopLevelName ty (NONE,id) /\ ALOOKUP E id = SOME (Builtin ann (MakeArray el bd) es))
Proof
  Cases_on `e` >> simp[subst_consts_expr_def,subst_consts_exprs_map] >>
  rename1 `TopLevelName rt ns` >> PairCases_on `ns` >>
  simp[subst_consts_expr_def,AllCaseEqs()]
QED

Theorem getter_safe_replacement_array_element[local]:
  supported_program tops /\ runtime_sym_env tops ce /\
  (!id r. ALOOKUP (module_consts_env tops []) id = SOME r ==>
     ~supported_expr_exists is_self_code r) /\
  ALOOKUP (module_consts_env tops []) id = SOME (Builtin ann (MakeArray el bd) es) /\ MEM e es ==>
  getter_safe runtime_sym_value (compile_expr ce ty e)
Proof
  strip_tac >> drule_all supported_program_const_replacement >> strip_tac >>
  `supported_pure_expr tops e` by
    (fs[supported_pure_expr_def,supported_pure_exprs_every,EVERY_MEM]) >>
  `~supported_expr_exists is_self_code e` by
    (qpat_assum `!id r. ALOOKUP _ _ = SOME _ ==> _` drule >>
     simp[supported_expr_exists_def,supported_exprs_exists_every,EVERY_MEM]) >>
  qspec_then `tops` mp_tac runtime_sym_generators >>
  disch_then (mp_tac o cj 1 o MATCH_MP runtime_sym_expression_contracts) >>
  disch_then (qspecl_then [`ce`,`ty`,`e`] mp_tac) >>
  simp[runtime_sym_expr_contract_def,supported_expr_def,getter_safe_def]
QED

Theorem getter_safe_constant_builtin_dispatch[local]:
  runtime_sym_env tops ce /\ constant_builtin bi /\
  ((!el bd. bi <> MakeArray el bd) ==> builtin_args_length_ok bi (LENGTH es)) /\
  (!e t. MEM e es ==> getter_safe runtime_sym_value (compile_expr ce t e)) /\
  (!ann el bd elems arg e t. MEM arg es /\ arg = Builtin ann (MakeArray el bd) elems /\ MEM e elems ==>
       getter_safe runtime_sym_value (compile_expr ce t e)) ==>
  getter_safe runtime_sym_value (compile_expr ce ty (Builtin rt bi es))
Proof
  strip_tac >> Cases_on `names_builtin bi es`
  >- (pop_assum mp_tac >> qid_spec_tac `es` >> qid_spec_tac `bi` >>
      recInduct names_builtin_ind >> simp[NoAsms,names_builtin_def] >>
      rpt strip_tac >> simp[getter_safe_def] >> ONCE_REWRITE_TAC[compile_expr_raw_def] >>
      simp[NoAsms,compile_expr_body_def,expr_type_def] >>
      qspec_then `tops` mp_tac runtime_sym_generators >>
      disch_then (strip_assume_tac o SRULE [runtime_sym_name_fastpath_clauses_def] o
                  MATCH_MP runtime_sym_generators_name_fastpath) >>
      rpt gen_tac >> strip_tac >> first_assum (drule_all_then ACCEPT_TAC)) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  ONCE_REWRITE_TAC[compile_expr_raw_def] >> simp[compile_expr_body_builtin_dispatch,expr_size_def] >>
  ONCE_REWRITE_TAC[compile_expr_raw_def] >> simp[SF ETA_ss] >>
  Cases_on `?op. bi = Bop op`
  >- (gvs[builtin_args_length_ok_def] >>
      `?a b. es = [a;b]` by (Cases_on `es` >> fs[LENGTH_EQ_NUM_compute]) >>
      gvs[] >> irule getter_safe_bop >> rpt conj_tac
      >- (rpt strip_tac >> irule getter_safe_child_callback >> fs[])
      >- (rpt strip_tac >> irule getter_safe_child_callback >> metis_tac[]) >>
      metis_tac[]) >>
  Cases_on `?el bd. bi = MakeArray el bd`
  >- (gvs[] >> irule getter_safe_constant_make_array >> rpt conj_tac
      >- (rpt strip_tac >> irule getter_safe_child_callback >> metis_tac[]) >>
      metis_tac[]) >>
  irule getter_safe_constant_builtin_simple >> fs[NOT_EXISTS_THM] >> rpt conj_tac
  >- (rpt strip_tac >> irule getter_safe_child_callback >> metis_tac[]) >>
  metis_tac[]
QED

Theorem runtime_sym_subst_constant_getter_base[local]:
  (!id r. ALOOKUP (module_consts_env tops []) id = SOME r ==>
     ~supported_expr_exists is_self_code r) /\ supported_program tops ==>
  !g. constant_expr [(NONE,tops)] g /\
      (supported_pure_expr tops g \/ supported_place_expr tops g) ==>
  !ce ty. runtime_sym_env tops ce ==>
     getter_safe runtime_sym_value
       (compile_expr ce ty (subst_consts_expr (module_consts_env tops []) g))
Proof
  strip_tac >> gen_tac >> measureInduct_on `expr_size g` >>
  Cases_on `g` >>
  gvs[constant_expr_def, pairTheory.FORALL_PROD, supported_pure_expr_def,
      supported_pure_exprs_every, supported_pure_fields_every, SF ETA_ss] >>
  rpt (gen_tac ORELSE disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS))
  >~ [`subst_consts_expr _ (TopLevelName _ _)`]
  >- (rename1 `TopLevelName rt ns` >> PairCases_on `ns` >>
      `ns0 = NONE` by fs[constant_expr_def, declared_constant_def] >>
      gvs[getter_safe_def] >> rpt strip_tac >>
      drule_all runtime_sym_subst_topname >> simp[])
  >~ [`subst_consts_expr _ (Literal _ _)`]
  >- (simp[getter_safe_def, subst_consts_expr_def] >>
      ONCE_REWRITE_TAC[compile_expr_def] >>
      simp[compile_expr_body_def,expr_type_def] >> metis_tac[runtime_sym_literal_vv])
  >~ [`subst_consts_expr _ (FlagMember _ _ _)`]
  >- (simp[getter_safe_def, subst_consts_expr_def] >>
      ONCE_REWRITE_TAC[compile_expr_def] >>
      simp[compile_expr_body_def, expr_type_def, runtime_sym_value_def, is_label_operand_def])
  >~ [`subst_consts_expr _ (IfExp _ _ _ _)`] >- suspend "ifexp"
  >~ [`subst_consts_expr _ (Subscript _ _ _)`] >- suspend "subscript"
  >~ [`subst_consts_expr _ (Attribute _ _ _)`] >- suspend "attribute"
  >~ [`subst_consts_expr _ (StructLit _ _ _)`] >- suspend "structlit"
  >~ [`subst_consts_expr _ (TypeBuiltin _ _ _ _)`] >- suspend "type_builtin"
  >> suspend "builtin"
QED

Resume runtime_sym_subst_constant_getter_base[ifexp]:
  simp[subst_consts_expr_def] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  ONCE_REWRITE_TAC[compile_expr_raw_def] >> simp[SF ETA_ss] >>
  irule getter_safe_ifexp_raw >>
  rpt conj_tac >> TRY (qexists `tops` >> first_assum ACCEPT_TAC) >>
  irule getter_safe_child_callback >> first_x_assum irule >> simp[]
QED

Resume runtime_sym_subst_constant_getter_base[subscript]:
  simp[getter_safe_def, subst_consts_expr_def] >>
  rpt gen_tac >> strip_tac >>
  drule_at (Pat `compile_expr _ _ (Subscript _ _ _) _ = _`)
    (GEN_ALL (MP_CANON runtime_sym_getter_subscript_expr_raw)) >>
  disch_then (qspec_then `tops` irule) >> simp[] >>
  `supported_place_expr tops e /\ supported_pure_expr tops e0` by metis_tac[] >>
  conj_tac
  >- (qpat_x_assum `!y. expr_size y < _ ==> _` (qspec_then `e` mp_tac) >>
      simp[getter_safe_def] >> metis_tac[]) >>
  qpat_x_assum `!y. expr_size y < _ ==> _` (qspec_then `e0` mp_tac) >>
  simp[getter_safe_def] >> metis_tac[]
QED

Resume runtime_sym_subst_constant_getter_base[attribute]:
  simp[subst_consts_expr_def] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  ONCE_REWRITE_TAC[compile_expr_raw_def] >>
  simp[compile_expr_body_def, expr_type_def] >> simp[SF ETA_ss] >>
  irule getter_safe_attribute_raw >> irule getter_safe_child_callback >>
  first_x_assum irule >> fs[] >> metis_tac[]
QED

Resume runtime_sym_subst_constant_getter_base[structlit]:
  simp[subst_consts_expr_def] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  ONCE_REWRITE_TAC[compile_expr_raw_def] >> simp[SF ETA_ss] >>
  irule getter_safe_struct_lit_raw >> reverse conj_tac >- (qexists_tac `tops` >> simp[]) >>
  pure_rewrite_tac[subst_consts_fields_maps, subst_consts_exprs_map] >> simp[MEM_MAP] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  irule getter_safe_child_callback >> first_x_assum irule >>
  fs[EVERY_MEM, MEM_MAP] >>
  rename1 `MEM fld l` >> PairCases_on `fld` >> gvs[] >>
  conj_tac >- (drule expr_struct_field_bound >> simp[]) >>
  first_x_assum irule >> qexists `(fld0,fld1)` >> simp[]
QED

Resume runtime_sym_subst_constant_getter_base[type_builtin]:
  `l = []` by (Cases_on `t0` >> gvs[constant_type_builtin_def, supported_type_builtin_form_def] >>
               Cases_on `l` >> gvs[]) >>
  gvs[subst_consts_expr_def, getter_safe_def] >> rpt strip_tac >>
  qspec_then `tops` mp_tac runtime_sym_generators >>
  disch_then (mp_tac o cj 1 o MATCH_MP runtime_sym_expression_contracts) >>
  disch_then (qspecl_then [`ce`,`ty`,`TypeBuiltin t1 t0 t []`] mp_tac) >>
  simp[runtime_sym_expr_contract_def, supported_pure_expr_def, supported_expr_def,
       supported_expr_exists_def, is_self_code_def, supported_pure_exprs_every] >>
  metis_tac[]
QED

Resume runtime_sym_subst_constant_getter_base[builtin]:
  simp[subst_consts_expr_def,subst_consts_exprs_map] >>
  irule getter_safe_constant_builtin_dispatch >> simp[] >> rpt conj_tac
  >- (simp[MEM_MAP,PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
      first_x_assum irule >> fs[EVERY_MEM] >>
      drule expr_list_member_bound >> simp[])
  >- (simp[MEM_MAP,PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `Builtin _ _ _ = subst_consts_expr _ _` (assume_tac o SYM) >>
      drule getter_subst_array_origins >> strip_tac >> gvs[]
      >- (fs[MEM_MAP,PULL_EXISTS] >> gvs[] >> first_x_assum irule >>
          fs[EVERY_MEM] >>
          `expr_size y < list_size expr_size l` by metis_tac[nested_array_child_bound] >>
          qpat_assum `!z. MEM z l ==> constant_expr _ z` (drule_then assume_tac) >>
          qpat_assum `!z. MEM z l ==> supported_pure_expr _ z` (drule_then assume_tac) >>
          fs[constant_expr_def,supported_pure_expr_def,supported_pure_exprs_every,EVERY_MEM] >>
          metis_tac[]) >>
      irule getter_safe_replacement_array_element >> metis_tac[])
  >- (Cases_on `b` >> gvs[supported_builtin_form_def] >>
      namedCases_on `l` ["", "x xs"] >> fs[builtin_args_length_ok_def] >>
      namedCases_on `xs` ["", "y ys"] >> fs[builtin_args_length_ok_def] >>
      Cases_on `ys` >> fs[builtin_args_length_ok_def]) >>
  qexists_tac `tops` >> simp[]
QED

Finalise runtime_sym_subst_constant_getter_base[local]

Theorem runtime_sym_public_getter_stmts:
  (!vis e g id ty slot. top = VariableDecl vis (Constant e (SOME g)) id ty slot ==>
     MEM top tops /\ constant_expr [(NONE,tops)] g) /\
  (!id e. ALOOKUP (module_consts_env tops []) id = SOME e ==>
    ~supported_expr_exists is_self_code e) /\
  public_getter top = SOME (mut,nr,rr,name,args,dflts,ret,gbody) /\
  supported_program tops /\ runtime_sym_env tops ce /\
  (!b v info s op s'. ~is_label_operand b /\ ~is_label_operand v /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_abi_encode_to_buf b v info s = (op,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) /\
  EVERY runtime_sym_inst (state_insts s) /\
  compile_stmts ce NoLoop ty (subst_consts_stmts (module_consts_env tops []) gbody) s =
    (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  namedCases_on `top` ["fvis fm fnr frr fid fa fd fr fb", "vis vm id typ slot",
    "vis tr id kt vt slot", "sid sf", "eid ef", "errid errargs", "flagid flags", "iid methods"] >>
  simp[public_getter_def]
  >- (Cases_on `vis` >> simp[public_getter_def, variable_getter_def] >>
      IF_CASES_TAC >> simp[]
      >- (strip_tac >> gvs[subst_consts_stmt_def, Once subst_consts_expr_def] >>
          irule runtime_sym_single_return_raw >>
          conj_tac >- first_assum ACCEPT_TAC >>
          goal_assum (drule_at (Pat `compile_stmts _ _ _ _ _ = _`)) >>
          simp[runtime_sym_loop_def] >> qexists_tac `tops` >> simp[] >> rpt strip_tac >>
          drule_all runtime_sym_subst_topname >> simp[]) >>
      namedCases_on `vm` ["e gb", "", "", ""] >> simp[]
      >- (Cases_on `gb` >> simp[]
          >- (pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
              qpat_x_assum `(\(a,b,c,d,e,f). _) (getter _ _ _ _) = _` mp_tac >>
              pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
              drule_all runtime_sym_subst_getter_stmts >> simp[]) >>
          pairarg_tac >> simp[] >> strip_tac >>
          qpat_x_assum `(\(a,b,c,d,e,f). _) (getter _ _ _ _) = _` mp_tac >>
          pairarg_tac >> gvs[] >> strip_tac >> gvs[subst_consts_stmt_def, subst_consts_expr_def] >>
          suspend "array_base") >>
      pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
      qpat_x_assum `(\(a,b,c,d,e,f). _) (getter _ _ _ _) = _` mp_tac >>
      pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
      drule_all runtime_sym_subst_getter_stmts >> simp[]) >>
  rename1 `public_getter (HashMapDecl vis _ _ _ _ _)` >>
  Cases_on `vis` >> simp[public_getter_def] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  drule_all runtime_sym_subst_getter_stmts >> simp[]
QED

Resume runtime_sym_public_getter_stmts[array_base]:
  drule_all runtime_sym_public_getter_base_supported >> strip_tac >>
  irule runtime_sym_single_return_raw >>
  conj_tac >- first_assum ACCEPT_TAC >>
  goal_assum (drule_at (Pat `compile_stmts _ _ _ _ _ = _`)) >>
  simp[runtime_sym_loop_def] >> qexists_tac `tops` >> simp[] >>
  `!ce ty s v s'. runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
     compile_expr ce ty (subst_consts_expr (module_consts_env tops []) x) s = (v,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ runtime_sym_value v` by
    (mp_tac runtime_sym_subst_constant_getter_base >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (qspec_then `x` mp_tac) >> simp[getter_safe_def] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`args`,`x`]
    (Q.INST [`E` |-> `module_consts_env tops []`] runtime_sym_subst_getter_spine)) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`ce`,`ty`] mp_tac) >> simp[]
QED
Finalise runtime_sym_public_getter_stmts
