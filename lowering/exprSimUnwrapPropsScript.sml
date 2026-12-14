(* Pure compiled-value read and postcondition transport. *)
Theory exprSimUnwrapProps
Ancestors
  exprSimProps freshWrites exprSimDefs loweringPosts list finite_map
  exprLowering compileEnv vyperAST vyperState valueEncoding
  valueEncodingProofs vyperTypeSystem venomInst venomState valueCopyBytes

(* A located result's post holds of the value it reads to: vv_at pins only
   memory places, and a value is not one. *)
Theorem vv_post_read_result:
  !func cenv cx e es sa sb s0 es' tv v vv s ctx.
    read_result cx tv es' = (INL v, es') /\
    vv_post H ctx func cenv cx e es sa sb s0 es' tv vv s ==>
    vv_post H ctx func cenv cx e es sa sb s0 es' (Value v) vv s
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_post_def]) >>
  `vv_holds cenv cx (post_value_type cenv e) (Value v) vv es' s` by
    (Cases_on `vv` >> fs[vv_holds_def, read_result_def, return_def] >>
     Cases_on `p.ptr_location` >>
     gvs[storage_holds_def, immutable_holds_def, read_result_def, return_def]
     >>~- ([`IS_SOME (ALOOKUP cenv.ce_modules src) (* a *)`],
           qexistsl_tac [`src`, `name`, `off`, `itv`, `iv`, `k`] >> simp[]) >>
     qexistsl_tac [`cenv.ce_module`, `name`, `off`, `itv`, `iv`, `k`] >> simp[]) >>
  `vv_at cenv cx (post_value_type cenv e) sa sb es' (Value v) vv s` by
    (Cases_on `vv` >> fs[vv_at_def, read_result_def, return_def] >>
     strip_tac >> rpt gen_tac >> strip_tac >>
     qpat_assum `p.ptr_location = LocMemory ==> _`
       (drule_then (drule_all_then strip_assume_tac)) >>
     simp[] >> metis_tac[]) >>
  `post_value_type cenv e <> expr_type e ==>
    vv_own cenv cx (post_value_type cenv e) sa sb es' (Value v) vv s` by
    (strip_tac >> Cases_on `vv` >> fs[vv_own_def, read_result_def, return_def] >>
     strip_tac >> rpt gen_tac >> strip_tac >>
     qpat_assum `p.ptr_location = LocMemory ==> _`
       (drule_then (drule_all_then ACCEPT_TAC))) >>
  `vv_place_ptr cenv cx es' s (Value v) vv` by
    (Cases_on `vv` >> simp[vv_place_ptr_def]) >>
  asm_rewrite_tac[vv_post_def]
QED

Theorem expr_post_of_vv_post_memory:
  !func cenv cx e es sa sb s0 es' v t p s ctx.
    vv_post H ctx func cenv cx e es sa sb s0 es' (Value v) (LocatedValue t p) s /\
    p.ptr_location = LocMemory /\ ~is_word_type t ==>
    expr_post H ctx func cenv cx e es sa sb s0 es' v p.ptr_operand s
Proof
  rw[vv_post_def, expr_post_def] >>
  drule_then assume_tac vv_at_memory_val_at >>
  qpat_x_assum `vv_at _ _ _ _ _ _ _ _ _` kall_tac >>
  gvs[read_result_def, return_def]
  >~ [`expr_val_own`]
  >- (gvs[vv_own_def, expr_val_own_def, is_bytestring_word_type] >>
      rpt strip_tac >> first_x_assum irule >>
      simp[SF SFY_ss, read_result_def, return_def]) >>
  qpat_x_assum `_ ==> vv_own _ _ _ _ _ _ _ _ _` kall_tac >>
  gvs[vv_holds_def, read_result_def, return_def, expr_val_rel_def,
      expr_val_at_def, is_bytestring_word_type] >>
  metis_tac[]
QED

Theorem expr_post_of_vv_post_load_physical:
  !func cenv cx e es sa sm sb s0 es' v t p op s1 s w ctx.
    vv_post H ctx func cenv cx e es sa sm s0 es' (Value v) (LocatedValue t p) s1 /\
    is_word_type (post_value_type cenv e) /\ sa.cs_next_var <= sm.cs_next_var /\
    stmt_state_rel H ctx func cenv cx es' s /\ eval_operand op s = SOME w /\
    (!tvt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME tvt ==>
           w = typed_val_to_w256 tvt v) /\
    (!x w'. not_fresh_at sm x /\ lookup_var x s1 = SOME w' ==>
            lookup_var x s = SOME w') /\
    (!aid b. FLOOKUP s1.vs_allocas aid = SOME b ==>
             FLOOKUP s.vs_allocas aid = SOME b) /\
    s.vs_memory = s1.vs_memory ==>
    expr_post H ctx func cenv cx e es sa sb s0 es' v op s
Proof
  rw[expr_post_def]
  >~ [`expr_val_rel`] >- gvs[expr_val_rel_def]
  >~ [`expr_val_at`] >- simp[expr_val_at_def]
  >~ [`expr_val_own`] >- simp[expr_val_own_def]
  >~ [`lookup_var x s`]
  >- (fs[vv_post_def] >> metis_tac[not_fresh_at_mono])
  >~ [`FLOOKUP s.vs_allocas`] >- fs[vv_post_def]
  >~ [`FLOOKUP s.vs_allocas`] >- fs[vv_post_def]
  >~ [`locals_kept`]
  >- (fs[vv_post_def] >> metis_tac[locals_kept_mem_tail])
  >~ [`pure_frame`]
  >- (fs[vv_post_def] >> metis_tac[pure_frame_mem_tail])
  >>
  qpat_x_assum `s.vs_memory = s1.vs_memory` SUBST1_TAC >>
  qpat_x_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_post_def]) >>
  first_x_assum (qspecl_then [`aid`, `off`, `sz`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

Theorem expr_post_of_vv_post_load:
  !func cenv cx e es sa sm sb s0 es' v t p op s1 s w ctx.
    vv_post H ctx func cenv cx e es sa sm s0 es' (Value v) (LocatedValue t p) s1 /\
    is_word_type (expr_type e) /\ sa.cs_next_var <= sm.cs_next_var /\
    stmt_state_rel H ctx func cenv cx es' s /\ eval_operand op s = SOME w /\
    (!tvt. evaluate_type (get_tenv cx) (expr_type e) = SOME tvt ==>
           w = typed_val_to_w256 tvt v) /\
    (!x w'. not_fresh_at sm x /\ lookup_var x s1 = SOME w' ==>
            lookup_var x s = SOME w') /\
    (!aid b. FLOOKUP s1.vs_allocas aid = SOME b ==>
             FLOOKUP s.vs_allocas aid = SOME b) /\
    s.vs_memory = s1.vs_memory ==>
    expr_post H ctx func cenv cx e es sa sb s0 es' v op s
Proof
  rpt gen_tac >> strip_tac >>
  `post_value_type cenv e = expr_type e` by simp[] >>
  qpat_x_assum `post_value_type cenv e = expr_type e`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
  drule_all expr_post_of_vv_post_load_physical >> simp[]
QED

Theorem expr_exit_exception_transport:
  !exc result.
    expr_res_ok (INR exc : value + exception) ==>
    (expr_exit (INR exc : eval_result + exception) result <=>
     expr_exit (INR exc : value + exception) result)
Proof
  rpt strip_tac >> gvs[expr_res_ok_def] >>
  Cases_on `result` >> simp[expr_exit_def]
QED
