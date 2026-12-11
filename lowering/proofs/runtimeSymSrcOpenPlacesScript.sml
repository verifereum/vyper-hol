Theory runtimeSymSrcOpenPlaces
Ancestors
  runtimeSymSrcGeneratorContracts runtimeSymSrcEmission runtimeSymSrcInterfaces
  runtimeSymSrcOperandSequences runtimeSymSrcContextComplete
  exprLowering compileEnv context list supportedExprs supportedExprTraverse
  finite_map venomInst loweringShapeDefs stackPlanTypes


Theorem runtime_sym_value_refs[local]:
  runtime_sym_value vv ==> EVERY (\op. ~is_label_operand op) (vv_refs vv)
Proof
  Cases_on `vv` >> simp[runtime_sym_value_def, vv_refs_def]
QED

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
  simp[runtime_sym_value_def, mk_ptr_def, runtime_sym_value_refs]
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

Theorem runtime_sym_lower_mapping_key[local]:
  (!op next. lower_value cfn ce (expr_type key) key s = (op,next) ==>
     EVERY runtime_sym_inst (state_insts next) /\ ~is_label_operand op) /\
  (!op st out next. EVERY runtime_sym_inst (state_insts st) /\
     ~is_label_operand op /\ compile_keccak256_key op F st = (out,next) ==>
     EVERY runtime_sym_inst (state_insts next) /\ ~is_label_operand out) /\
  EVERY runtime_sym_inst (state_insts s) /\
  lower_mapping_key cfn ce kt key s = (out,s') ==>
  EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand out
Proof
  strip_tac >>
  `!op. compile_bytestring_hash op = compile_keccak256_key op F` by
    simp[compile_bytestring_hash_def, compile_keccak256_key_def] >>
  Cases_on `is_bytestring_type kt` >> fs[lower_mapping_key_def]
  >- (Cases_on `bytestring_literal_hash key` >> fs[]
      >- (Cases_on `lower_value cfn ce (expr_type key) key s` >>
          fs[comp_bind_def] >>
          qpat_assum `!a b c d. _ /\ _ /\ compile_keccak256_key _ _ _ = _ ==> _`
            drule_all >> simp[]) >>
      gvs[comp_return_def, is_label_operand_def]) >>
  qpat_assum `!a b. lower_value _ _ _ _ _ = _ ==> _` drule_all >> simp[]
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
  `EVERY (\op. ~is_label_operand op) (vv_refs bv)` by
    simp[runtime_sym_value_refs] >>
  simp[NoAsms] >>
  suspend "branches"
QED

Resume runtime_sym_subscript_step[branches]:
  markerLib.RESUME_TAC >>
  (Cases_on `place_type ce be` >> simp[NoAsms]
   >- (strip_tac >>
       `!st hop hs. EVERY runtime_sym_inst (state_insts st) /\
                    lower_mapping_key cfn ce t key st = (hop,hs) ==>
                    EVERY runtime_sym_inst (state_insts hs) /\
                    ~is_label_operand hop` by
         (rpt gen_tac >> strip_tac >> irule runtime_sym_lower_mapping_key >>
          asm_rewrite_tac[] >> qexistsl [`ce`, `cfn`, `key`, `t`, `st`] >>
          asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
          asm "key_safe" (drule_at (Pat `lower_value _ _ _ _ _ = _`)) >>
          asm_rewrite_tac[]) >>
       qpat_x_assum `comp_bind _ _ _ = (v,s')` mp_tac >>
       CONV_TAC (DEPTH_CONV (ETA_CONV ORELSEC HO_REWR_CONV (GSYM comp_bind_assoc))) >>
       strip_tac >> irule runtime_sym_locate_sequence >>
       goal_assum (drule_at (Pos last)) >> rpt gen_tac >> strip_tac >>
       irule runtime_sym_operand_sequence >> goal_assum (drule_at (Pos last)) >>
       conj_tac
       >- (rpt gen_tac >> BETA_TAC >> strip_tac >>
           qpat_assum `!bop k s out s'. _ /\ _ /\ _ /\
             compile_mapping_subscript bop k s = (out,s') ==> _`
             (drule_at (Pos last)) >> asm_rewrite_tac[]) >>
       rpt gen_tac >> strip_tac >>
       qpat_assum `!st hop hs. _ /\ lower_mapping_key _ _ _ _ st = (hop,hs) ==> _`
         (drule_at (Pos last)) >> asm_rewrite_tac[]) >>
   Cases_on `t` >> simp[NoAsms]
   >~ [`comp_bind (compile_tuple_subscript _ _) _ bs = (v,s') ==> _`]
   >- suspend "tuple"
   >~ [`comp_bind (compile_tuple_subscript _ _) _ bs = (v,s') ==> _`]
   >- suspend "tuple"
   >> suspend "array")
QED

Resume runtime_sym_subscript_step[tuple]:
  markerLib.RESUME_TAC >>
  (simp[NoAsms, comp_bind_def, comp_return_def] >>
   pairarg_tac >> pop_assum (fn th => assume_tac th >> simp[NoAsms, th]) >>
   strip_tac >>
   qpat_x_assum `LocatedValue _ _ = v` (SUBST_ALL_TAC o SYM) >>
   qpat_x_assum `_ = s'` (SUBST_ALL_TAC o SYM) >>
   qpat_assum `!bop off s out s'. _ /\ _ /\
     compile_tuple_subscript bop off s = (out,s') ==> _` drule_all >>
   simp[NoAsms, runtime_sym_value_def, mk_ptr_def] >> strip_tac >>
   asm_rewrite_tac[])
QED

Resume runtime_sym_subscript_step[array]:
  markerLib.RESUME_TAC >>
  (simp[NoAsms, comp_bind_def, comp_return_def] >>
   Cases_on `lower_value cfn ce ty key bs` >> simp[NoAsms] >>
   asm "key_safe" (drule_at (Pat `lower_value _ _ _ _ _ = _`)) >>
   asm_rewrite_tac[] >> strip_tac >>
   pairarg_tac >> pop_assum (fn th => assume_tac th >> simp[NoAsms, th]) >>
   strip_tac >>
   qpat_x_assum `LocatedValue _ _ = v` (SUBST_ALL_TAC o SYM) >>
   qpat_x_assum `_ = s'` (SUBST_ALL_TAC o SYM) >>
   qpat_assum `!ce loc bop idx dyn count ws sz signed s out s'. _` drule_all >>
   simp[NoAsms, runtime_sym_value_def, mk_ptr_def, EVERY_APPEND, COND_RAND,
        is_label_operand_def] >> asm_rewrite_tac[COND_ID])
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
  (* The recursive evaluator carries ancestors; the public wrapper drops them. *)
  `!cfn ce target s op loc pt ancestors s'.
     (!e ty. supported_target_exists (\x. x = e) target ==>
             runtime_sym_expr_contract tops cfn ce ty e) /\
     runtime_sym_env tops ce /\
     ~supported_target_exists is_self_code target /\
     (!e. supported_target_exists (\x. x = e) target ==>
          supported_expr tops e \/ supported_place_expr tops e \/
          supported_effect_place_expr tops e) /\
     EVERY runtime_sym_inst (state_insts s) /\
     compile_target_reference cfn ce target s = (((op,loc,pt),ancestors),s') ==>
     EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op`
    suffices_by (suspend "projection") >>
  map_every qx_gen_tac [`cfn`,`ce`,`target`] >>
  measureInduct_on `vyperAST$base_assignment_target_size target` >>
  Cases_on `target` >> rpt gen_tac >> strip_tac
  >- suspend "name"
  >- suspend "top_name"
  >- suspend "subscript"
  >> suspend "attribute"
QED

Resume runtime_sym_target_ptr[projection]:
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `compile_target_reference cfn ce target s` >>
  rename1 `compile_target_reference cfn ce target s = (ref,t)` >>
  PairCases_on `ref` >>
  qpat_x_assum `compile_get_target_ptr _ _ _ _ = _` mp_tac >>
  qpat_assum `compile_target_reference cfn ce target s = _`
    (fn th => simp[NoAsms, compile_get_target_ptr_def, comp_bind_def, comp_return_def, th]) >>
  strip_tac >>
  qpat_assum `!cfn ce target s op loc pt ancestors s'. _`
    (drule_at (Pos last)) >> asm_rewrite_tac[]
QED

Resume runtime_sym_target_ptr[name]:
  rpt (qpat_x_assum `!x. _` kall_tac) >>
  rename1 `compile_target_reference _ ce (NameTarget id) st = _` >>
  qpat_x_assum `compile_target_reference _ _ _ _ = _` mp_tac >>
  simp[NoAsms, compile_target_reference_def] >>
  Cases_on `FLOOKUP ce.ce_vars id` >> simp[NoAsms, comp_return_def]
  >- (strip_tac >> gvs[is_label_operand_def]) >>
  rename1 `FLOOKUP ce.ce_vars id = SOME entry` >>
  Cases_on `entry` >> simp[NoAsms, comp_return_def] >>
  strip_tac >> gvs[is_label_operand_def] >>
  drule_all runtime_sym_env_local >> simp[runtime_sym_loc_def]
QED

Resume runtime_sym_target_ptr[top_name]:
  rpt (qpat_x_assum `!x. _` kall_tac) >>
  rename1 `compile_target_reference _ ce (TopLevelNameTarget id) st = _` >>
  qpat_x_assum `compile_target_reference _ _ _ _ = _` mp_tac >>
  simp[NoAsms, compile_target_reference_def, LET_THM] >>
  Cases_on `FLOOKUP ce.ce_module_vars id` >> simp[NoAsms, comp_return_def]
  >- (strip_tac >> gvs[is_label_operand_def]) >>
  rename1 `FLOOKUP ce.ce_module_vars id = SOME entry` >>
  Cases_on `entry` >> simp[NoAsms, comp_return_def] >>
  strip_tac >> gvs[is_label_operand_def]
QED

Resume runtime_sym_target_ptr[attribute]:
  rename1 `compile_target_reference cfn ce (AttributeTarget b fld) st = _` >>
  qpat_x_assum `!y. vyperAST$base_assignment_target_size y < _ ==> _`
    (qspec_then `b` mp_tac) >>
  simp[NoAsms, vyperASTTheory.expr_size_def] >> strip_tac >>
  Cases_on `compile_target_reference cfn ce b st` >>
  rename1 `compile_target_reference cfn ce b st = (ref,bs)` >>
  PairCases_on `ref` >>
  rename1 `compile_target_reference cfn ce b st = (((bop,bloc,bpt),banc),bs)` >>
  `EVERY runtime_sym_inst (state_insts bs) /\ ~is_label_operand bop` by
    (first_x_assum irule >>
     qpat_x_assum `!ce loc bop idx dyn count ws sz signed s out s'. _` kall_tac >>
     qpat_x_assum `!op b s out s'. _` kall_tac >>
     qpat_x_assum `!bop key s out s'. _` kall_tac >>
     fs[supported_expr_exists_def] >> metis_tac[]) >>
  rpt (qpat_x_assum `!x. _` kall_tac) >>
  qpat_x_assum `compile_target_reference _ _ (AttributeTarget _ _) _ = _` mp_tac >>
  qpat_assum `compile_target_reference cfn ce b st = _`
    (fn th => simp[NoAsms, Once compile_target_reference_def, comp_bind_def, LET_THM, th]) >>
  pairarg_tac >> simp[NoAsms, comp_return_def] >> strip_tac >>
  drule runtime_sym_emit_op_result >> simp[is_label_operand_def] >>
  strip_tac >> gvs[]
QED

Resume runtime_sym_target_ptr[subscript]:
  rename1 `compile_target_reference cfn ce (SubscriptTarget b e) st = _` >>
  qpat_x_assum `!y. vyperAST$base_assignment_target_size y < _ ==> _`
    (qspec_then `b` mp_tac) >>
  simp[NoAsms, vyperASTTheory.expr_size_def] >> strip_tac >>
  Cases_on `compile_target_reference cfn ce b st` >>
  rename1 `compile_target_reference cfn ce b st = (ref,bs)` >>
  PairCases_on `ref` >>
  rename1 `compile_target_reference cfn ce b st = (((bop,bloc,bpt),banc),bs)` >>
  `EVERY runtime_sym_inst (state_insts bs) /\ ~is_label_operand bop` by
    (first_x_assum irule >>
     qpat_x_assum `!ce loc bop idx dyn count ws sz signed s out s'. _` kall_tac >>
     qpat_x_assum `!op b s out s'. _` kall_tac >>
     qpat_x_assum `!bop key s out s'. _` kall_tac >>
     fs[supported_expr_exists_def] >> metis_tac[]) >>
  `supported_target_exists (\x. x = e) (SubscriptTarget b e)` by
    (simp[NoAsms, supported_expr_exists_def] >> disj2_tac >>
     irule supported_expr_exists_root >> simp[NoAsms]) >>
  `~supported_expr_exists is_self_code e` by
    (qpat_assum `~supported_target_exists is_self_code _` mp_tac >>
     simp[NoAsms, supported_expr_exists_def]) >>
  `!op t. lower_value cfn ce (expr_type e) e bs = (op,t) ==>
     EVERY runtime_sym_inst (state_insts t) /\ ~is_label_operand op` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `runtime_sym_lower_value_clause tops` mp_tac >>
     rewrite_tac[runtime_sym_lower_value_clause_def] >>
     disch_then irule >> qexistsl [`ce`,`cfn`,`e`,`bs`,`expr_type e`] >>
     asm_rewrite_tac[] >>
     conj_tac
     >- (qpat_assum `!x. _ ==> supported_expr _ x \/ _`
           (qspec_then `e` (drule_then ACCEPT_TAC))) >>
     qpat_assum `!x ty. _ ==> runtime_sym_expr_contract _ _ _ ty x`
       (qspecl_then [`e`,`expr_type e`] (drule_then ACCEPT_TAC))) >>
  pop_assum (mk_asm "key_safe") >>
  qpat_x_assum `!x ty. _ ==> runtime_sym_expr_contract _ _ _ ty x` kall_tac >>
  qpat_x_assum `!x. _ ==> supported_expr _ x \/ _` kall_tac >>
  qpat_x_assum `!s op loc pt ancestors s'. _` kall_tac >>
  qpat_x_assum `compile_target_reference _ _ (SubscriptTarget _ _) _ = _` mp_tac >>
  qpat_assum `compile_target_reference cfn ce b st = _`
    (fn th => simp[NoAsms, Once compile_target_reference_def, comp_bind_def, LET_THM, th]) >>
  Cases_on `bpt` >> simp[NoAsms]
  >- suspend "array" >>
  rename1 `compile_target_reference _ _ _ _ = (((_,_,SOME base_place),_),_)` >>
  Cases_on `base_place` >> simp[NoAsms]
  >- suspend "map" >>
  rename1 `compile_target_reference _ _ _ _ = (((_,_,SOME (ValPT base_ty)),_),_)` >>
  Cases_on `base_ty` >> simp[NoAsms] >>
  FIRST [rename1 `compile_target_reference _ _ _ _ = (((_,_,SOME (ValPT (TupleT _))),_),_)` >>
         suspend "tuple", suspend "array"]
QED

Resume runtime_sym_target_ptr[map]:
  rename1 `compile_target_reference cfn ce b st = (((bop,bloc,SOME (MapPT kt vt)),banc),bs)` >>
  `!hp hs. lower_mapping_key cfn ce kt e bs = (hp,hs) ==>
     EVERY runtime_sym_inst (state_insts hs) /\ ~is_label_operand hp` by
    (rpt gen_tac >> strip_tac >> irule runtime_sym_lower_mapping_key >>
     asm_rewrite_tac[] >> qexistsl [`ce`, `cfn`, `e`, `kt`, `bs`] >>
     asm_rewrite_tac[] >> asm "key_safe" ACCEPT_TAC) >>
  pop_assum (mk_asm "map_key_safe") >>
  Cases_on `lower_mapping_key cfn ce kt e bs` >>
  rename1 `lower_mapping_key cfn ce kt e bs = (hp,hs)` >>
  asm "map_key_safe" (qspecl_then [`hp`,`hs`] mp_tac) >>
  simp[NoAsms] >> strip_tac >>
  qpat_assum `lower_mapping_key cfn ce kt e bs = _`
    (fn th => simp[NoAsms, comp_bind_def, th]) >>
  pairarg_tac >> asm_rewrite_tac[] >> simp[NoAsms, comp_return_def] >> strip_tac >>
  qpat_assum `!bop key s out s'. _` (drule_at (Pos last)) >>
  asm_rewrite_tac[]
QED

Resume runtime_sym_target_ptr[tuple]:
  rpt (qpat_x_assum `!x. _` kall_tac) >>
  simp[NoAsms, compile_tuple_subscript_def, comp_bind_def] >>
  pairarg_tac >> simp[NoAsms, comp_return_def] >> strip_tac >>
  drule runtime_sym_emit_op_result >> simp[is_label_operand_def] >>
  strip_tac >> gvs[]
QED

Resume runtime_sym_target_ptr[array]:
  markerLib.RESUME_TAC >>
  Cases_on `lower_value cfn ce (expr_type e) e bs` >>
  rename1 `lower_value cfn ce (expr_type e) e bs = (kp,ks)` >>
  asm "key_safe" (qspecl_then [`kp`,`ks`] mp_tac) >>
  simp[NoAsms] >> strip_tac >>
  qpat_assum `lower_value cfn ce (expr_type e) e bs = _`
    (fn th => simp[NoAsms, comp_bind_def, th]) >>
  pairarg_tac >> asm_rewrite_tac[] >> simp[NoAsms, comp_return_def] >> strip_tac >>
  qpat_assum `!ce loc bop idx dyn count ws sz signed s out s'. _`
    (drule_at (Pos last)) >> asm_rewrite_tac[]
QED

Finalise runtime_sym_target_ptr
