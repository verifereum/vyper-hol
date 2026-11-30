(* Liveness of a borrowed storage result using the linked source typing
   and the observed region at the reached source state. *)
Theory bodyCreateBorrowedLive
Ancestors
  vyperFiniteStoragePreservation accountsRelProps vyperStoragePlaceObserved
  exprBodyPreTypingProps exprBodyPreCallSafetyProps loweringPosts
  vyperTypeInvariants vyperTypeEnv vyperValue vyperContext vyperState
  vyperStorageFootprint vyperInterpreter vyperAST exprLowering
  vyperTypeSoundness vyperTypeExtCallCore words arithmetic
  vyperTypeExprSoundness loweringStateRelDefs

Theorem create_borrowed_storage_live:
  expr_body_pre_mods mods ce cx env e es /\
  valid_horizon cx es H ee.storage_trace /\
  eval_expr cx e es = (INL raw,ee) /\ vv_place_ptr ce cx ee t raw vv /\
  (!tag p. vv = LocatedValue tag p /\
    (p.ptr_location = LocStorage \/ p.ptr_location = LocTransient) ==>
    tag = expr_type e /\ (!v. raw <> Value v)) ==>
  vv_storage_live H cx vv ee t
Proof
  Cases_on `vv` >- simp[] >>
  strip_tac >> rename1 `vv_place_ptr ce cx ee t raw (LocatedValue tag p)` >>
  Cases_on `p.ptr_location = LocStorage \/ p.ptr_location = LocTransient`
  >- (drule_then strip_assume_tac expr_body_pre_mods_runtime_typing >>
      drule_then assume_tac expr_body_pre_mods_call_evaluation_safe >>
      `eval_result_typed (env,cx,ee) raw (Type (expr_type e))` by
        (irule (cj 2 typed_expr_success_preserves_type) >>
         fs[runtime_consistent_def] >> metis_tac[]) >>
      `env.type_defs = get_tenv cx` by metis_tac[runtime_consistent_get_tenv] >>
      `tag = expr_type e /\ !v. raw <> Value v` by
        (qpat_assum `!tag' p'. _ ==> _` (qspecl_then [`tag`,`p`] mp_tac) >> simp[]) >>
      Cases_on `raw` >> gvs[eval_result_typed_def] >>
      rename1 `PlaceR pl` >> Cases_on `pl` >>
      gvs[vv_place_ptr_def,runtime_place_typed_def,place_type_value_def,slot_loc_def,return_def] >>
      rename1 `StoragePlace tr slot leaf` >>
      `storage_read_live H tr (get_storage cx ee tr) slot leaf` by
        (Cases_on `type_slot_size leaf = 0`
         >- simp[storage_read_live_def,w2n_lt,LESS_IMP_LESS_OR_EQ] >>
         drule_all eval_expr_observed_region >> strip_tac >>
         `MEM (tr,n2w offset,tv) (FST H)` by
           (irule storage_observations_ok_root >> fs[valid_horizon_def] >> metis_tac[]) >>
         irule storage_place_observed_read_live >> simp[storage_place_observed_def] >>
         qexistsl [`n2w offset`,`tv`,`path`,`delta`] >> simp[]) >>
      Cases_on `tr` >> gvs[vv_storage_live_def]) >>
  gvs[vv_storage_live_def]
QED
