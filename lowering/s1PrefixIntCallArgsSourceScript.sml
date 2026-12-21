(* Source-side facts for composing the two argument stages. *)
Theory s1PrefixIntCallArgsSource
Ancestors
  s1PrefixDefs s1PrefixFrame vyperFiniteStoragePreservation
  vyperStorageFootprint vyperInterpreter vyperState
  vyperStorageTrace bodyFullIntCallArgs exprBodyPreProps bodyGhostSiteFragment
  loweringShapeDefs compilerInstructionSuffix venomInst rich_list

Theorem intcall_args_preallocation_placement:
  gas_origin_ptr_path F (DF,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G1,tn1) /\
  contract_inv mods exps ctx cenv cx /\ MEM func ctx.ctx_functions /\
  alloca_inv s /\ ghost_sites_placed ctx G s /\
  cs_extends sa sb /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
  (sb = sa \/ ?n buf. compile_alloc_buffer n sa = (buf,sb)) ==>
  ghost_sites_placed ctx G1 t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule ghost_sites_placed_compiled_fragment >>
  qpat_assum `gas_origin_ptr_path F _ _ [] _` (irule_at Any) >>
  qpat_assum `contract_inv _ _ ctx cenv cx` (irule_at Any) >>
  qpat_assum `fn_has_code sa sb func` (irule_at Any) >>
  asm_rewrite_tac[] >>
  qpat_x_assum `sb = sa \/ _` strip_assume_tac
  >- simp[added_insts_def, DROP_LENGTH_NIL] >>
  drule_then strip_assume_tac added_insts_allocate >> simp[mk_inst_def]
QED

Theorem intcall_args_aggregate_physical_type:
  body_inv tops ctx cenv cx /\
  expr_body_pre cenv cx tenv e ee /\
  compile_expr cenv (expr_type e) e ci = (vv,cm) /\
  ~is_word_type dty /\ ~is_bytestring_type dty /\
  type_widens_to (get_tenv cx) (expr_type e) dty ==>
  vv_type vv = lowered_value_type cenv e
Proof
  strip_tac >> drule_all body_inv_expr_body_pre_mods >> strip_tac >>
  drule_all intcall_args_aggregate_physical_type_mods >> simp[]
QED

Theorem intcall_args_prefix_stack:
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) (cx with stk updated_by f) st0
    source (es,s,G,tn) =
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 source (es,s,G,tn)
Proof
  simp[gas_prefix_full_def, request_site_def, storage_trace_domain_def,
       valid_horizon_def, storage_well_formed_on_stk, storage_observations_ok_stk]
QED

Theorem intcall_args_prefix_source_replay:
  (!tail. source (es with gas_obs := tail) = source' (es' with gas_obs := tail)) /\
  es.storage_trace = es'.storage_trace /\ es.requests = es'.requests ==>
  (gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 source (es,s,G,tn) =
   gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 source' (es',s,G,tn))
Proof
  strip_tac >> simp[gas_prefix_full_def]
QED

Theorem intcall_args_failed_lock_prefix:
  ~s.vs_halted /\ storage_trace_frame source /\
  lock_if_nr cx nr view es = (INR err,failed) /\
  (!tail. source (es with gas_obs := tail) =
    (INR err,failed with <|scopes := es.scopes; gas_obs := tail|>)) ==>
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 source (es,s,G,tn)
Proof
  strip_tac >>
  `?tr. failed.storage_trace = es.storage_trace ++ tr /\
        EVERY (\ob. !rq oc. ob = StorageOutcome rq oc ==> computed_precompile rq) tr` by
    (qpat_x_assum `lock_if_nr _ _ _ _ = _` mp_tac >>
     Cases_on `nr` >> simp[lock_if_nr_def, return_def] >>
     Cases_on `cx.nonreentrant_slot` >> simp[raise_def] >>
     simp[acquire_nonreentrant_lock_def, ignore_bind_def, bind_def,
          record_storage_event_def, get_transient_storage_def,
          update_transient_def, return_def, raise_def, check_not_static_def,
          check_def, assert_def, COND_RATOR] >>
     rpt IF_CASES_TAC >>
     rw[bind_def, return_def, raise_def, update_transient_def, assert_def] >> simp[]) >>
  irule gas_prefix_full_no_outcome >> simp[listTheory.DROP_APPEND1]
QED
