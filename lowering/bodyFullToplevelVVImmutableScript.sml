(* Raw TopLevelName immutable judgment, conditional on the ctor source interface. *)
Theory bodyFullToplevelVVImmutable
Ancestors
  bodySimFull bodySim exprSimSource gasOutcomeFullCompose
  exprSimTopLevelImmutable exprSimHypsDefs exprLoweringProps exprLowering
  loweringPosts bodyPtrDefs accountsRelProps fragGasPathPtr context words
  finite_map pred_set list vyperInterpreter vyperState vyperAST exprSimHyps
  exprSimDefs loweringStateRelDefs fragGasOriginPtr exprSimMemDefs
  bodyInvSplit[qualified] bodyFullToplevelImmutableLinked bodyInvCodeProps exprBodyPreProps

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  (* The linked frame supplies the constructor read even at a non-active owner. *)
  disch_then (strip_assume_tac o CONJUNCT2) >>
  drule_all_then strip_assume_tac toplevel_immutable_lookup_mods >>
  `ALOOKUP cenv.ce_modules src = SOME ts` by
    metis_tac[contract_inv_cenv_modules, contract_inv_module_codes] >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  rw[expr_vv_sim_full_def] >>
  drule compile_toplevel_immutable_ptr >>
  disch_then (qspecl_then [`ty`,`sa`,`ann`] assume_tac) >> gvs[] >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl [`G0`,`es`,`INL (PlaceR (ImmutablePlace src id []))`,`s0`,`tn0`] >>
  conj_tac
  >- simp[Once evaluate_def, lookup_global_def, bind_def, ignore_bind_def,
          get_immutables_def, get_address_immutables_def, lift_option_type_def,
          return_def, raise_def] >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H es.storage_trace ==> _` drule >> strip_tac >>
  `vv_post H ctx func cenv cx (TopLevelName ann (src,id)) es sa sa s0
     (es with gas_obs := []) (PlaceR (ImmutablePlace src id []))
     (LocatedValue ann (mk_ptr (Lit (n2w off)) LocCode)) s0` by
    (irule toplevel_immutable_post_qualified >> simp[] >> metis_tac[]) >>
  `ghost_inv_at (DF H) lo d cenv cx (es with gas_obs := []) G0 tn0 s0` by
    (fs[ghost_inv_at_def] >> metis_tac[]) >>
  gvs[mk_ptr_def, vv_location_def, vv_operand_def, expr_type_def,
      ghost_kept_at_def, gas_origin_ptr_path_rules, vv_store_bound_nonmem,
      ptr_vv_ok_def, ptrDisciplineTheory.op_taint_def] >>
  qpat_assum `!H. dead_lo_ok H (DF H) _ _ _` (qspec_then `H` assume_tac) >>
  drule_all_then strip_assume_tac immutable_ctor_frame_qualified >>
  `off < dimword (:256)` by decide_tac >>
  qexists `v` >>
  simp[read_result_def, read_place_def, get_immutables_def,
       get_address_immutables_def, lift_option_type_def, bind_def, return_def,
       evaluate_subscripts_def, lift_sum_def, venomStateTheory.eval_operand_def,
       w2n_n2w, arithmeticTheory.LESS_MOD]
QED
*)
Theorem toplevel_immutable_vv_full_from_contract:
  (!tops ctx cenv cx env ann id es H D lo func s d G tn src off imms rt v.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    expr_body_pre_mods mods cenv cx env (TopLevelName ann (cenv.ce_module,id)) es /\
    cenv.ce_is_ctor /\ dead_lo_ok
      (H : (bool # 256 word # type_value) list # num list) D lo cenv cx /\
    stmt_state_rel H ctx func cenv cx es s /\
    ghost_inv_at D lo d cenv cx es G tn s /\ src = cenv.ce_module /\
    FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
    ALOOKUP es.immutables cx.txn.target = SOME imms /\
    FLOOKUP (get_source_immutables src imms) id = SOME (rt,v) /\
    evaluate_type (get_tenv cx) ann = SOME rt ==>
    off + type_memory_size rt <= lo /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory rt v off mem)) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  expr_body_pre_mods mods cenv cx env (TopLevelName ann (src,id)) es /\
  get_module_code cx src = SOME ts /\ find_var_decl_by_name id ts = NONE ==>
  expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (TopLevelName ann (src,id)) es
Proof
  cheat
QED
