structure bodyAppendProofLib : sig
  val append_no_param : Thm.thm -> Thm.thm
  val append_compiled_placement : Q.tmquote -> Q.tmquote -> Thm.thm -> Abbrev.tactic
  val append_rhs_run_tac : Q.tmquote -> Q.tmquote -> Q.tmquote ->
    Q.tmquote -> Q.tmquote -> Abbrev.tactic
end = struct

open HolKernel boolLib bossLib
open bodyGhostSiteFragmentTheory bodyFullPredsTheory bodyFullPredsModsTheory
open bodyFullOfVVTheory exprVvLinkedProjectionTheory
open bodyFullAssignImmutableFrontierTheory exprSimAbiDecodeComposeTheory
open exprLoweringTheory compileEnvTheory venomInstTheory

val append_no_param = SIMP_RULE (srw_ss()) [] o
  Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`];

fun append_compiled_placement sa sb path =
  qpat_assum `contract_inv _ _ ctx cenv cx` (fn inv =>
    mp_tac (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
      (Q.INST [`sa` |-> sa, `sb` |-> sb] ghost_sites_placed_compiled_fragment)) path) inv)) >>
  disch_then (match_mp_tac o REWRITE_RULE [AND_IMP_INTRO]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC;

fun append_rhs_run_tac start shadow_start st gh taint =
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx elem e mid` by
    (irule exprVvLinkedProjectionTheory.expr_vv_sim_full_mods_imp >>
     qpat_assum `body_expr_full_ok_mods _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     qpat_x_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func cenv env ty es.
       _ ==> expr_sim_full_mods F _ _ _ _ _ _ /\ _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,`shadow_ctx`,
                     `func`,`shadow_func`,`cenv`,`env`,`elem`,`mid`] mp_tac) >>
     simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs,
          bodyFullPredsTheory.body_const_cells_agree_state_updates]) >>
  qpat_assum `expr_body_pre_mods _ _ _ _ e mid`
    (strip_assume_tac o MATCH_MP bodyFullAssignImmutableFrontierTheory.body_post_value_read_typed_mods) >>
  rename1 `evaluate_type _ (post_value_type cenv e) = SOME rhs_ty` >>
  qpat_assum `expr_body_pre_mods _ _ _ _ e mid`
    (assume_tac o MATCH_MP bodyFullAssignImmutableFrontierTheory.body_post_type_allocation_bound_mods) >>
  (rename1 (`compile_expr cenv elem e` @ start @ ` = (rhs_vv,rhs_cut)`) ORELSE
    (qpat_assum `lower_value compile_expr cenv elem e _ = (vop,sm)`
       (mp_tac o REWRITE_RULE [exprLoweringTheory.lower_value_def,compileEnvTheory.comp_bind_def]) >>
     pairarg_tac >> simp[] >> strip_tac >>
     rename1 `unwrap_value cenv rhs_vv rhs_cut = (vop,sm)`)) >>
  mp_tac (Q.INST [`ty` |-> `elem`,`es` |-> `mid`,`rty` |-> `rhs_ty`]
    (SPEC_ALL bodyFullOfVVTheory.expr_sim_full_of_vv_with_refs_and_owner)) >>
  (impl_tac >-
    (simp[SF CONJ_ss, IgnAsm `mid = _`] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then
    [`st0`,start,`sm`,shadow_start,`shadow_sm`,`vop`,st,gh,taint,`rhs_vv`,`rhs_cut`]
    mp_tac) >>
  (impl_tac >- (simp[SF CONJ_ss] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac;

end
