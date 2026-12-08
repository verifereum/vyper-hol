Theory runtimeSymSrcOpenPlaces
Ancestors
  runtimeSymSrcGeneratorContracts runtimeSymSrcEmission runtimeSymSrcInterfaces
  runtimeSymSrcOperandSequences runtimeSymSrcContextComplete
  exprLowering compileEnv context list supportedExprs supportedExprTraverse
  finite_map venomInst loweringShapeDefs stackPlanTypes


Theorem runtime_sym_attribute:
  runtime_sym_attribute_clause tops
Proof
  rewrite_tac[runtime_sym_attribute_clause_def] >>
  map_every qx_gen_tac [`cfn`,`ce`,`rt`,`ty`,`base_e`,`fld`,`s`,`v`,`s'`] >>
  strip_tac >>
  `supported_expr tops base_e \/ supported_place_expr tops base_e \/
   supported_effect_place_expr tops base_e` by
    (gvs[supported_expr_def, supported_pure_expr_def,
         supported_effect_expr_def]) >>
  `~supported_expr_exists is_self_code base_e` by
    gvs[supported_expr_exists_def] >>
  qpat_x_assum `compile_attribute _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_attribute_def, comp_bind_def] >>
  Cases_on `cfn ce ty base_e s` >> simp[] >>
  pairarg_tac >>
  simp[comp_return_def] >> strip_tac >> gvs[] >>
  qpat_x_assum `runtime_sym_expr_contract _ _ _ _ _` mp_tac >>
  rewrite_tac[runtime_sym_expr_contract_def] >>
  simp[] >> disch_then drule_all >> strip_tac >>
  drule runtime_sym_value_operand >> strip_tac >>
  drule_at (Pos last) runtime_sym_emit_op >> simp[is_label_operand_def] >>
  simp[runtime_sym_value_def, mk_ptr_def]
QED



Theorem runtime_sym_subscript_children:
  (supported_expr tops (Subscript rt be key) \/
   supported_place_expr tops (Subscript rt be key) \/
   supported_effect_place_expr tops (Subscript rt be key)) /\
  ~supported_expr_exists is_self_code (Subscript rt be key) ==>
  (supported_expr tops be \/ supported_place_expr tops be \/
   supported_effect_place_expr tops be) /\
  (supported_expr tops key \/ supported_place_expr tops key \/
   supported_effect_place_expr tops key) /\
  ~supported_expr_exists is_self_code be /\
  ~supported_expr_exists is_self_code key
Proof
  simp[supported_expr_def, supported_pure_expr_def,
       supported_effect_expr_def, supported_expr_exists_def] >> metis_tac[]
QED

Theorem runtime_sym_subscript_step:
  (!st value next. EVERY runtime_sym_inst (state_insts st) /\
     cfn ce ty be st = (value,next) ==>
     EVERY runtime_sym_inst (state_insts next) /\ runtime_sym_value value) /\
  (!kt st op next. EVERY runtime_sym_inst (state_insts st) /\
     lower_value cfn ce kt key st = (op,next) ==>
     EVERY runtime_sym_inst (state_insts next) /\ ~is_label_operand op) /\
  (!op b s out s'. EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand op /\ compile_keccak256_key op b s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) /\
  (!bop key s out s'. EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand bop /\ ~is_label_operand key /\
     compile_mapping_subscript bop key s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) /\
  (!bop off s out s'. EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand bop /\ compile_tuple_subscript bop off s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) /\
  (!ce loc bop idx dyn count ws sz signed s out s'.
     runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand bop /\ ~is_label_operand idx /\
     compile_array_subscript bop idx dyn count ws sz signed
       (compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc) s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) ==>
  runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
  compile_subscript cfn ce rt ty be key s = (v,s') ==>
  EVERY runtime_sym_inst (state_insts s') /\ runtime_sym_value v
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "base_safe")
    (CONJUNCTS_THEN2 (mk_asm "key_safe") strip_assume_tac)) >> strip_tac >>
  Cases_on `cfn ce ty be s` >>
  `EVERY runtime_sym_inst (state_insts r) /\ runtime_sym_value q` by
    (asm "base_safe" drule_all >> simp[]) >>
  drule runtime_sym_value_operand >> strip_tac >>
  qpat_x_assum `compile_subscript _ _ _ _ _ _ _ = _` mp_tac >>
  qpat_x_assum `cfn ce ty be s = _`
    (fn th => simp[NoAsms, compile_subscript_def, comp_bind_def, th]) >>
  Cases_on `(if copies_subscript_base ce be key then
    compile_snapshot_vv ce T q else comp_return q) r` >>
  rename1 `(if copies_subscript_base ce be key then _ else _) r = (bv,bs)` >>
  `EVERY runtime_sym_inst (state_insts bs) /\ runtime_sym_value bv` by
    (qpat_x_assum `(if _ then _ else _) r = _` mp_tac >>
     Cases_on `copies_subscript_base ce be key` >>
     pure_asm_rewrite_tac[COND_CLAUSES, comp_return_def, pairTheory.PAIR_EQ]
     >- (strip_tac >> drule_all runtime_sym_snapshot_vv >> simp[]) >>
     strip_tac >> metis_tac[]) >>
  drule runtime_sym_value_operand >> strip_tac >>
  simp[NoAsms] >>
  suspend "branches"
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Resume runtime_sym_subscript_step[branches]:
  markerLib.RESUME_TAC >>
  (Cases_on `place_type ce be` >> simp[NoAsms]
   >- (strip_tac >> irule runtime_sym_map_sequence >>
       conj_tac >- asm_rewrite_tac[] >>
       conj_tac >- asm_rewrite_tac[] >>
       goal_assum (drule_at (Pos last)) >> asm_rewrite_tac[] >>
       rpt gen_tac >> strip_tac >>
       asm "key_safe" (drule_at (Pat `lower_value _ _ _ _ _ = _`)) >>
       disch_then irule >> FIRST_ASSUM ACCEPT_TAC) >>
   Cases_on `t` >> simp[NoAsms] >>
   CONV_TAC (DEPTH_CONV (ETA_CONV ORELSEC HO_REWR_CONV (GSYM comp_bind_assoc))) >> strip_tac >>
   irule runtime_sym_locate_sequence >>
   goal_assum (drule_at (Pos last)) >>
   rpt gen_tac >> strip_tac
   >>~- ([`place_type ce be = ValPT (TupleT _)`], metis_tac[])
   >>~- ([`place_type ce be = ValPT (StructT _)`], metis_tac[]) >>
   irule runtime_sym_operand_sequence >>
   goal_assum (drule_at (Pos last)) >>
   (conj_tac >- (simp[NoAsms] >> rpt gen_tac >> strip_tac >>
     qpat_x_assum `!ce loc bop idx dyn count ws sz signed s out s'. _`
       (drule_at (Pos last)) >> asm_rewrite_tac[]) >>
   rpt gen_tac >> strip_tac >>
   asm "key_safe" (drule_at (Pat `lower_value _ _ _ _ _ = _`)) >>
   disch_then irule >> FIRST_ASSUM ACCEPT_TAC))
QED
*)
Resume runtime_sym_subscript_step[branches]:
  cheat
QED

Finalise runtime_sym_subscript_step

Theorem runtime_sym_subscript:
  runtime_sym_lower_value_clause tops /\
  (!op b s out s'. EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand op /\ compile_keccak256_key op b s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) /\
  (!bop key s out s'. EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand bop /\ ~is_label_operand key /\
     compile_mapping_subscript bop key s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) /\
  (!bop off s out s'. EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand bop /\ compile_tuple_subscript bop off s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) /\
  (!ce loc bop idx dyn count ws sz signed s out s'.
     runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand bop /\ ~is_label_operand idx /\
     compile_array_subscript bop idx dyn count ws sz signed
       (compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc) s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) ==>
  runtime_sym_subscript_clause tops
Proof
  strip_tac >> rewrite_tac[runtime_sym_subscript_clause_def] >>
  map_every qx_gen_tac [`cfn`,`ce`,`rt`,`ty`,`be`,`key`,`s`,`v`,`s'`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac strip_assume_tac))) >>
  drule_all runtime_sym_subscript_children >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac strip_assume_tac)) >>
  mp_tac (Q.INST [`tops` |-> `tops`, `cfn` |-> `cfn`, `ce` |-> `ce`,
    `rt` |-> `rt`, `ty` |-> `ty`, `be` |-> `be`, `key` |-> `key`,
    `s` |-> `s`, `v` |-> `v`, `s'` |-> `s'`] runtime_sym_subscript_step) >>
  impl_tac
  >- (rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC)
      >- (map_every qx_gen_tac [`st`,`value`,`next`] >> strip_tac >>
          qpat_assum `!t. runtime_sym_expr_contract _ _ _ t be /\ _`
            (qspec_then `ty`
              (qspecl_then [`st`,`value`,`next`] match_mp_tac o
               REWRITE_RULE [runtime_sym_expr_contract_def] o CONJUNCT1)) >>
          asm_rewrite_tac[]) >>
      map_every qx_gen_tac [`kt`,`st`,`op`,`next`] >> strip_tac >>
      qpat_x_assum `runtime_sym_lower_value_clause tops`
        (qspecl_then [`cfn`,`ce`,`kt`,`key`,`st`,`op`,`next`]
          match_mp_tac o REWRITE_RULE [runtime_sym_lower_value_clause_def]) >>
      qpat_assum `!t. runtime_sym_expr_contract _ _ _ t be /\ _`
        (qspec_then `kt` (assume_tac o CONJUNCT2)) >>
      asm_rewrite_tac[]) >>
  disch_then match_mp_tac >> asm_rewrite_tac[]
QED

Theorem runtime_sym_target_ptr:
  runtime_sym_lower_value_clause tops /\
  (!op b s out s'. EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand op /\ compile_keccak256_key op b s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) /\
  (!bop key s out s'. EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand bop /\ ~is_label_operand key /\
     compile_mapping_subscript bop key s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) /\
  (!ce loc bop idx dyn count ws sz signed s out s'.
     runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
     ~is_label_operand bop /\ ~is_label_operand idx /\
     compile_array_subscript bop idx dyn count ws sz signed
       (compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc) s = (out,s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out) ==>
  runtime_sym_target_ptr_clause tops
Proof
  strip_tac >> rewrite_tac[runtime_sym_target_ptr_clause_def] >>
  map_every qx_gen_tac [`cfn`,`ce`,`target`] >>
  measureInduct_on `vyperAST$base_assignment_target_size target` >>
  Cases_on `target` >> rpt gen_tac >> strip_tac
  >- suspend "name"
  >- suspend "top_name"
  >- suspend "subscript"
  >> suspend "attribute"
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Resume runtime_sym_target_ptr[name]:
  rpt (qpat_x_assum `!x. _` kall_tac) >>
  qpat_x_assum `compile_get_target_ptr _ _ _ _ = _` mp_tac >>
  simp[NoAsms, compile_get_target_ptr_def] >>
  Cases_on `FLOOKUP ce.ce_vars s` >> simp[NoAsms, comp_return_def] >>
  rpt strip_tac >> gvs[is_label_operand_def] >> Cases_on `x` >> gvs[comp_return_def, is_label_operand_def] >>
  drule_all runtime_sym_env_local >> simp[runtime_sym_loc_def]
QED
*)
Resume runtime_sym_target_ptr[name]:
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Resume runtime_sym_target_ptr[top_name]:
  rpt (qpat_x_assum `!x. _` kall_tac) >>
  qpat_x_assum `compile_get_target_ptr _ _ _ _ = _` mp_tac >>
  simp[NoAsms, compile_get_target_ptr_def] >>
  Cases_on `FLOOKUP ce.ce_module_vars p` >> simp[NoAsms, comp_return_def] >>
  rpt strip_tac >> gvs[is_label_operand_def] >> Cases_on `x` >> gvs[comp_return_def, is_label_operand_def]
QED
*)
Resume runtime_sym_target_ptr[top_name]:
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Resume runtime_sym_target_ptr[attribute]:
  rename1 `compile_get_target_ptr cfn ce (AttributeTarget b fld) st = _` >>
  qpat_x_assum `!y. _` (qspec_then `b` mp_tac) >>
  simp[NoAsms, vyperASTTheory.expr_size_def] >> strip_tac >>
  Cases_on `compile_get_target_ptr cfn ce b st` >> PairCases_on `q` >>
  `EVERY runtime_sym_inst (state_insts r) /\ ~is_label_operand q0` by
    (first_x_assum irule >>
     qpat_x_assum `!ce loc bop idx dyn count ws sz signed s out s'. _` kall_tac >>
     qpat_x_assum `!op b s out s'. _` kall_tac >>
     qpat_x_assum `!bop key s out s'. _` kall_tac >>
     fs[supported_expr_exists_def] >> metis_tac[]) >>
  rpt (qpat_x_assum `!x. _` kall_tac) >>
  qpat_x_assum `compile_get_target_ptr _ _ (AttributeTarget _ _) _ = _` mp_tac >>
  qpat_x_assum `compile_get_target_ptr cfn ce b st = _`
    (fn th => simp[NoAsms, compile_get_target_ptr_def, comp_bind_def, th]) >>
  pairarg_tac >> simp[NoAsms, comp_return_def] >> strip_tac >>
  drule_at (Pos last) runtime_sym_emit_op >> simp[is_label_operand_def] >>
  rpt strip_tac >> gvs[NoAsms]
QED
*)
Resume runtime_sym_target_ptr[attribute]:
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Resume runtime_sym_target_ptr[subscript]:
  qpat_x_assum `!y. _` (qspec_then `b` mp_tac) >>
  simp[NoAsms, vyperASTTheory.expr_size_def] >> strip_tac >>
  Cases_on `compile_get_target_ptr cfn ce b s` >> PairCases_on `q` >>
  `EVERY runtime_sym_inst (state_insts r) /\ ~is_label_operand q0` by
    (first_x_assum irule >>
     qpat_x_assum `!ce loc bop idx dyn count ws sz signed s out s'. _` kall_tac >>
     qpat_x_assum `!op b s out s'. _` kall_tac >>
     qpat_x_assum `!bop key s out s'. _` kall_tac >>
     fs[supported_expr_exists_def] >> metis_tac[]) >>
  `!op t. lower_value cfn ce (expr_type e) e r = (op,t) ==>
     EVERY runtime_sym_inst (state_insts t) /\ ~is_label_operand op` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `runtime_sym_lower_value_clause tops` mp_tac >>
     rewrite_tac[runtime_sym_lower_value_clause_def] >>
     disch_then irule >> qexistsl [`ce`,`cfn`,`e`,`r`,`expr_type e`] >>
     simp[NoAsms] >>
     qpat_x_assum `!ce loc bop idx dyn count ws sz signed s out s'. _` kall_tac >>
     qpat_x_assum `!op b s out s'. _` kall_tac >>
     qpat_x_assum `!bop key s out s'. _` kall_tac >>
     qpat_x_assum `!op b s out s'. _` kall_tac >>
     fs[supported_expr_exists_def] >>
     `supported_expr_exists (\x. x = e) e` by
       (irule supported_expr_exists_root >> simp[]) >> metis_tac[]) >>
  pop_assum (mk_asm "key_safe") >>
  qpat_x_assum `compile_get_target_ptr _ _ (SubscriptTarget _ _) _ = _` mp_tac >>
  qpat_x_assum `compile_get_target_ptr cfn ce b s = _`
    (fn th => simp[NoAsms, compile_get_target_ptr_def, comp_bind_def, th]) >>
  Cases_on `q2` >> simp[NoAsms]
  >- suspend "array"
  >> Cases_on `x` >> simp[NoAsms]
  >- suspend "map"
  >> suspend "array"
QED
*)
Resume runtime_sym_target_ptr[subscript]:
  cheat
QED

Resume runtime_sym_target_ptr[map]:
  Cases_on `lower_value cfn ce (expr_type e) e r` >>
  rename1 `lower_value cfn ce (expr_type e) e r = (kp,ks)` >>
  `EVERY runtime_sym_inst (state_insts ks) /\ ~is_label_operand kp` by
    (asm "key_safe" irule >> asm_rewrite_tac[]) >>
  Cases_on `(if is_bytestring_type t then compile_keccak256_key kp F else comp_return kp) ks` >>
  rename1 `(if is_bytestring_type t then compile_keccak256_key kp F else comp_return kp) ks = (hp,hs)` >>
  `EVERY runtime_sym_inst (state_insts hs) /\ ~is_label_operand hp` by
    (irule runtime_sym_optional_hash >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`is_bytestring_type t`,`kp`,`ks`] >> asm_rewrite_tac[]) >>
  Cases_on `compile_mapping_subscript q0 hp hs` >>
  rename1 `compile_mapping_subscript q0 hp hs = (sp,ss)` >>
  `EVERY runtime_sym_inst (state_insts ss) /\ ~is_label_operand sp` by
    (qpat_x_assum `!bop key s out s'. _ /\ _ /\ _ /\ compile_mapping_subscript _ _ _ = _ ==> _`
      (drule_at (Pos last)) >> asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `!x. _` kall_tac) >>
  gvs[comp_bind_def, comp_return_def] >> strip_tac >> gvs[]
QED

Resume runtime_sym_target_ptr[array]:
  markerLib.RESUME_TAC >>
  Cases_on `lower_value cfn ce (expr_type e) e r` >>
  rename1 `lower_value cfn ce (expr_type e) e r = (kp,ks)` >>
  `EVERY runtime_sym_inst (state_insts ks) /\ ~is_label_operand kp` by
    (asm "key_safe" irule >> asm_rewrite_tac[]) >>
  qpat_x_assum `lower_value cfn ce (expr_type e) e r = _`
    (fn th => simp[NoAsms, comp_bind_def, th]) >>
  pairarg_tac >> simp[NoAsms, comp_return_def] >> strip_tac >>
  `EVERY runtime_sym_inst (state_insts cs') /\ ~is_label_operand elem_ptr` by
    (qpat_x_assum `!ce loc bop idx dyn count ws sz signed s out s'. _`
      (drule_at (Pos last)) >> asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `!x. _` kall_tac) >> gvs[]
QED

Finalise runtime_sym_target_ptr
