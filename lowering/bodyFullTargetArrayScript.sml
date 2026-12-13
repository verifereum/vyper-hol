(* The element suffix of a subscript into an array target on the joint
   line: the bounds guard and element-pointer arithmetic after the index
   (subscript_tail_full, bodyFullTargetSubscript).

   TOP-LEVEL:
     target_array_tail_full -- subscript_tail_full when the base is an array *)
Theory bodyFullTargetArray
Ancestors
  bodyInvSplit[qualified] bodyInvCodeProps
  bodyFullTargetArraySuffix
  bodyFullTargetSubscript bodyFullTargetDefs bodySimFull targetPlaceSim
  vyperTypeSystem vyperInterpreter vyperState gasOutcomeFullBindMods[qualified]
  bodyPtrDefs vyperStorageFootprint

Theorem target_array_tail_full:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  type_place_target env bt = SOME (Type (ArrayT et bd)) ==>
  subscript_tail_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cenv cx env bt e es
Proof
  strip_tac >> simp[subscript_tail_full_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et bd
     st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
     mid1 t1 G1 tn1 mid2 t2 G2 tn2` by
    (simp[array_tail_packet_def] >>
     conj_tac >- metis_tac[] >>
     gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
       (drule_then strip_assume_tac) >> simp[]) >>
  `ctor_immutable_kept lo
     (vyperSubscriptOverlap$expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
     cenv cx s0 tn0 t2 tn2` by
    (qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
       (qspec_then `storage_trace_horizon mid2.storage_trace` mp_tac) >>
     simp[GSYM storage_trace_domain_def]) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  drule_then (irule_at Any) target_array_suffix_full >> simp[] >>
  rpt gen_tac >> disch_then (qx_choose_then `pv'` strip_assume_tac) >>
  qexists_tac `pv'` >> simp[] >> fs[ctor_immutable_kept_def] >>
  metis_tac[]
QED
