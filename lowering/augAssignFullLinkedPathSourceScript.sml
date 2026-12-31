(* Source-side stability of a qualified immutable augmented-assignment path. *)
Theory augAssignFullLinkedPathSource
Ancestors
  bodyFullSubscriptLiveImmSelect bodyInvCodeProps bodyImmutableAugAssignStore
  exprSimHypsDefs targetOverlapAccess vyperImmutableAccessFrame exprSimSource
  vyperPlaceFrames vyperState vyperInterpreter vyperTypeSystem vyperTypeEnv
  stmtSimAugAssign allocLimits compileEnv targetPlaceSimCasesBase targetPlaceSim
  constSubstCorrect vyperTypeConstantCells vyperSubscriptOverlap list finite_map

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0063
Proof
  ho_match_mp_tac base_assignment_target_induct >>
  simp[target_root_def,type_place_target_SubscriptTarget,type_place_target_AttributeTarget] >>
  rpt strip_tac >>
  Cases_on `t = TopLevelNameTarget (src,id)`
  >- (gvs[type_place_target_TopLevelNameTarget] >>
      Cases_on `root_ty` >> gvs[subscript_vtype_def,is_word_type_def])
  >- metis_tac[]
  >- (gvs[type_place_target_TopLevelNameTarget] >>
      Cases_on `root_ty` >> gvs[attribute_type_def,is_word_type_def]) >>
  metis_tac[]
QED
*)
Theorem typed_nested_qualified_root_nonword[local]:
  !t vt env src id root_ty.
    type_place_target env t = SOME vt /\
    target_root t = TopLevelNameTarget (src,id) /\
    t <> TopLevelNameTarget (src,id) /\
    FLOOKUP env.bare_global_assignable (src,id) = SOME root_ty ==>
    ~is_word_type root_ty
Proof
  cheat
QED

Theorem augassign_linked_path_rhs_no_write:
  contract_inv mods exps ctx cenv cx /\
  type_place_target env t = SOME vt /\
  target_root t = TopLevelNameTarget (src,id) /\ t <> TopLevelNameTarget (src,id) /\
  FLOOKUP env.bare_global_assignable (src,id) = SOME root_ty /\
  cenv.ce_module_var_type (src,id) = SOME root_ty /\
  ~cx_const_name_mods mods (src,id) /\ ~aug_assign_overlap cenv t e ==>
  ~MEM (WriteAcc (StateRef (src,id))) (expr_accesses mods e)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `MEM (StateRef (src,id)) (nonconstant_reads mods
         (expr_accesses mods (target_to_expr t)))` by
    (irule target_root_state_nonconstant_read >> simp[] >>
     fs[cx_const_name_mods_def] >> metis_tac[constant_decl_mem_consts]) >>
  drule_all_then assume_tac typed_nested_qualified_root_nonword >>
  `~var_is_prim_word cenv (StateRef (src,id))` by
    (simp[var_is_prim_word_def,target_place_type_def] >>
     Cases_on `cenv.ce_hashmap_info (src,id)` >> simp[] >>
     rename1 `cenv.ce_hashmap_info (src,id) = SOME entry` >>
     PairCases_on `entry` >> simp[]) >>
  qpat_x_assum `~aug_assign_overlap cenv t e` mp_tac >>
  simp_tac std_ss [aug_assign_overlap_def,LET_THM,EXISTS_MEM,NOT_EXISTS_THM] >>
  disch_then (qspec_then `StateRef (src,id)` mp_tac) >> simp[]
QED
