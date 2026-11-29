(* Source declaration of a linked storage-array base. *)
Theory arraySlotBaseDeclMods
Ancestors
  exprSimTopLevelProps exprSimHypsDefs allocLimits
  vyperTypeGlobalLookupSoundness

Theorem array_slot_base_storage_decl_mods:
  expr_sim_inv_mods mods cenv cx env es /\
  well_typed_expr env (TopLevelName ann (src,id)) /\
  ~const_name_root_mods mods (TopLevelName ann (src,id)) /\
  array_slot_base cenv (TopLevelName ann (src,id)) /\
  get_module_code cx src = SOME ts ==>
  ?tr typ id_str. find_var_decl_by_name id ts = SOME (StorageVarDecl tr typ,id_str)
Proof
  simp[const_name_root_mods_def] >> strip_tac >>
  `?loc. FLOOKUP cenv.ce_module_vars (src,id) = SOME loc /\
         (!off. loc <> ImmutableLoc off)` by
    (qpat_x_assum `array_slot_base _ _` mp_tac >> simp[array_slot_base_def] >>
     Cases_on `FLOOKUP cenv.ce_module_vars (src,id)` >> simp[] >>
     rename1 `SOME loc` >> Cases_on `loc` >> simp[]) >>
  `FLOOKUP env.bare_globals (src,id) = NONE` by
    (Cases_on `FLOOKUP env.bare_globals (src,id)` >> simp[] >>
     fs[expr_sim_inv_mods_def] >>
     qpat_x_assum `!src id ty. FLOOKUP env.bare_globals (src,id) = SOME ty /\ _ ==> _`
       drule >> simp[]) >>
  fs[expr_sim_inv_mods_def] >>
  Cases_on `find_var_decl_by_name id ts`
  >- (drule_all toplevel_find_NONE_bare_global >> simp[]) >>
  PairCases_on `x` >> Cases_on `x0` >> gvs[] >>
  drule_all TopLevelName_Type_HashMapVarDecl_impossible >> simp[]
QED
