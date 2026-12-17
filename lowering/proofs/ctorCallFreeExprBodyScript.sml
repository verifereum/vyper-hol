(* Open expression body: recursive callbacks are assumed only at its children. *)
Theory ctorCallFreeExprBody
Ancestors
  list pair vyperAST compileEnv venomInst loweringShapeDefs emitHelper context exprLowering
  ctorCallFreeRules ctorCallFreeCallbacks e2eDeployDefs supportedExprTraverse
  exprSimHypsDefs

Theorem outcomes_free_ifexp_body[local]:
  P INVALID /\ P JNZ /\ P JMP /\ P ASSIGN ==>
  (
  (!st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (lower_value cfn cenv (BaseT BoolT) cond_e st)))) /\
  (!et st. MEM et [then_e;else_e] ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn cenv ty et st)))) /\
  (!rty aty vv st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_ifexp_arm cenv rty aty vv st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr_body cfn bfn tfn cenv ty
        (IfExp ety cond_e then_e else_e) st)))
  )
Proof
  strip_tac >> strip_tac >> fs[DISJ_IMP_THM, FORALL_AND_THM] >>
  Cases_on `is_word_type ety` >>
  simp[compile_expr_body_def, expr_type_def, LET_THM] >>
  rpt (ho_match_mp_tac (REWRITE_RULE [comp_bind_def, LET_THM] every_state_insts_bind_suffix)
       >> conj_tac
       >- simp[every_state_insts_fresh_var_suffix, every_state_insts_fresh_label_suffix,
               every_state_insts_new_block_suffix, opcode_every_emit_inst_suffix,
               every_state_insts_return_suffix, opcode_every_merge_else_edge_suffix,
               every_state_insts_ignore_bind_suffix, opcode_every_merge_then_edge_suffix,
               opcode_every_emit_void_suffix] >>
       gen_tac >> BETA_TAC) >>
  simp[]
QED

(* Direct helper contracts are guarded by the actual parent constructor;
   callers obtain them from the child-restricted callback interfaces. *)
Theorem outcomes_free_expr_body:
  P INVALID /\ P JNZ /\ P JMP /\ P ASSIGN ==>
  (
  (!rty lit st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_literal_vv rty lit st)))) /\
  (!rty name st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_name_vv cenv rty name st)))) /\
  (!vv st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (unwrap_value cenv vv st)))) /\
  (!sz st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_alloc_buffer sz st)))) /\
  (!rty aty vv st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_ifexp_arm cenv rty aty vv st)))) /\
  (!ptr ws sz ctor imm loc st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_dynarray_pop ptr ws sz ctor imm loc st)))) /\
  (!rty aty a bty b mty m st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_addmod_names cenv rty aty a bty b mty m st)))) /\
  (!rty aty a bty b mty m st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_mulmod_names cenv rty aty a bty b mty m st)))) /\
  (!rty aty a bty b st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_powmod256_names cenv rty aty a bty b st)))) ==>
  !e.
  ~supported_expr_exists R e /\ ~supported_expr_exists root2 e /\
  (!child ety st. expr_size child < expr_size e /\
      ~supported_expr_exists R child /\ ~supported_expr_exists root2 child ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn cenv ety child st)))) /\
  (!ann bi args st. e = Builtin ann bi args ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (bfn cenv ann ty bi args st)))) /\
  (!ann tb rty args st. e = TypeBuiltin ann tb rty args ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (tfn cenv ann ty tb rty args st)))) /\
  (!ann base_e idx_e st. e = Subscript ann base_e idx_e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_subscript cfn cenv ann ty base_e idx_e st)))) /\
  (!ann base_e fname st. e = Attribute ann base_e fname ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_attribute cfn cenv ann ty base_e fname st)))) /\
  (!ann name fields buf off st. e = StructLit ann name fields ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_struct_lit cfn cenv (StructT name) fields buf off st)))) /\
  (!ann target st. e = Pop ann target ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_get_target_ptr cfn cenv target st)))) /\
  (!ann target args d st. e = Call ann target args d ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_call cfn cenv ann ty target args d st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr_body cfn bfn tfn cenv ty e st)))
  )
Proof
  strip_tac >>
  `P INVALID` by simp[] >>
  strip_tac >> gen_tac >> strip_tac >>
  Cases_on `e` >> gvs[supported_expr_exists_def, expr_call_root_def] >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (Call ann target args d)`] >-
    simp[compile_expr_body_def, expr_type_def] >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (IfExp ann cond_e then_e else_e)`] >-
    (ho_match_mp_tac (MP outcomes_free_ifexp_body
       (LIST_CONJ (map ASSUME [``P INVALID:bool``, ``P JNZ:bool``, ``P JMP:bool``, ``P ASSIGN:bool``]))) >>
     simp[] >> conj_tac >-
       (ho_match_mp_tac every_state_insts_lower_value >> simp[] >>
        first_x_assum irule >> simp[]) >>
     rpt strip_tac >> gvs[] >> first_x_assum irule >> simp[]) >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (Builtin ann bi args)`] >-
    (Cases_on `names_builtin bi args` >-
       (qpat_x_assum `names_builtin bi args` mp_tac >>
        map_every qid_spec_tac [`args`,`bi`] >>
        recInduct names_builtin_ind >>
        simp[names_builtin_def, compile_expr_body_def, expr_type_def]) >>
     simp[compile_expr_body_builtin_dispatch]) >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (Pop ann target)`] >-
    (simp[compile_expr_body_def] >> rpt strip_tac >>
     rpt (pairarg_tac >> gvs[]) >> metis_tac[SND]) >>
  simp[compile_expr_body_def, expr_type_def] >~ [`FLOOKUP cenv.ce_module_vars nsid`] >-
    (rpt gen_tac >> CASE_TAC >> gvs[] >-
       (rpt (pairarg_tac >> gvs[]) >> `P INVALID` by simp[] >>
        metis_tac[SRULE [] (Q.INST [`opc` |-> `INVALID`] opcode_every_emit_inst_suffix), SND]) >>
     CASE_TAC >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
     `P INVALID` by simp[] >>
     metis_tac[SRULE [] (Q.INST [`opc` |-> `INVALID`] opcode_every_emit_inst_suffix), SND]) >>
  rpt strip_tac >> rpt (pairarg_tac >> gvs[]) >> metis_tac[SND]
QED

Theorem opcode_every_expr_body:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!rty lit st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_literal_vv rty lit st)))) /\
  (!rty name st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_name_vv cenv rty name st)))) /\
  (!vv st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (unwrap_value cenv vv st)))) /\
  (!sz st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_alloc_buffer sz st)))) /\
  (!rty aty vv st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_ifexp_arm cenv rty aty vv st)))) /\
  (!ptr ws sz ctor imm loc st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_dynarray_pop ptr ws sz ctor imm loc st)))) /\
  (!rty aty a bty b mty m st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_addmod_names cenv rty aty a bty b mty m st)))) /\
  (!rty aty a bty b mty m st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_mulmod_names cenv rty aty a bty b mty m st)))) /\
  (!rty aty a bty b st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_powmod256_names cenv rty aty a bty b st)))) ==>
  !e.
  ~supported_expr_exists R e /\ ~supported_expr_exists root2 e /\
  (!child ety st. expr_size child < expr_size e /\
      ~supported_expr_exists R child /\ ~supported_expr_exists root2 child ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn cenv ety child st)))) /\
  (!ann bi args st. e = Builtin ann bi args ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (bfn cenv ann ty bi args st)))) /\
  (!ann tb rty args st. e = TypeBuiltin ann tb rty args ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (tfn cenv ann ty tb rty args st)))) /\
  (!ann base_e idx_e st. e = Subscript ann base_e idx_e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_subscript cfn cenv ann ty base_e idx_e st)))) /\
  (!ann base_e fname st. e = Attribute ann base_e fname ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_attribute cfn cenv ann ty base_e fname st)))) /\
  (!ann name fields buf off st. e = StructLit ann name fields ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_struct_lit cfn cenv (StructT name) fields buf off st)))) /\
  (!ann target st. e = Pop ann target ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_get_target_ptr cfn cenv target st)))) /\
  (!ann target args d st. e = Call ann target args d ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_call cfn cenv ann ty target args d st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr_body cfn bfn tfn cenv ty e st)))
  )
Proof
  strip_tac >> match_mp_tac outcomes_free_expr_body >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED
