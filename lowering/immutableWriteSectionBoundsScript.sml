(* Bounds for the qualified root of a constructor write. *)
Theory immutableWriteSectionBounds
Ancestors immutableRegionTypingProps bodyInvSplit bodyInvCodeProps bodyPtrDefs
  exprSimHypsDefs compileEnv vyperContext vyperTypeSystem finite_map option

Theorem immutable_write_section_bounds:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  dead_lo_ok (H : (bool # 256 word # type_value) list # num list) D lo ce cx /\ ce.ce_is_ctor /\
  FLOOKUP ce.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (src,id) = SOME ity /\
  evaluate_type (get_tenv cx) ity = SOME itv ==>
  off + type_memory_size itv <= lo
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `lo = imm_len_mods mods` by fs[dead_lo_ok_def] >>
  drule_then assume_tac contract_inv_immutable_section_layout >>
  qpat_assum `immutable_section_layout_mods mods ce`
    (strip_assume_tac o REWRITE_RULE [immutable_section_layout_mods_def]) >>
  `?size. immutable_region_mods mods src id off size` by
    (qpat_assum `!s n o1. FLOOKUP _ (s,n) = _ <=> _`
      (qspecl_then [`src`,`id`,`off`] (irule o iffLR)) >> first_assum ACCEPT_TAC) >>
  pop_assum strip_assume_tac >>
  drule_all_then strip_assume_tac immutable_region_mods_type >>
  `ty = ity` by metis_tac[SOME_11] >>
  `tv = itv` by metis_tac[SOME_11] >>
  qpat_assum `!s n o1 len. immutable_region_mods _ s n o1 len ==> _`
    (drule_then assume_tac) >> fs[]
QED
