Theory bodyFullForArrayItemReserved
Ancestors
  loweringPosts compileEnv loweringStateRelDefs vyperState venomState finite_map
  exprLoweringProps[qualified]

(* The installed environment names only the already reserved outer pointers
   and the item pointer, which was allocated before the copy. *)
Theorem array_item_reserved_at_entry:
  cenv_top_ext c bc (FEMPTY :: es.scopes) /\
  local_ptrs_reserved c sa /\ local_ptrs_reserved bc sb /\
  FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) capacity) /\
  (!name. name <> id ==> FLOOKUP bc.ce_vars name = FLOOKUP c.ce_vars name) /\
  not_fresh_at sa xd ==>
  local_ptrs_reserved bc sa
Proof
  strip_tac >>
  `bc.ce_imm_alloca = c.ce_imm_alloca` by
    fs[cenv_top_ext_def,compile_env_component_equality] >>
  fs[local_ptrs_reserved_def] >> rpt strip_tac >>
  Cases_on `n1 = id` >> fs[] >> metis_tac[]
QED

Theorem array_item_not_local:
  cenv_top_ext c bc (FEMPTY :: es.scopes) /\
  lookup_scopes id es.scopes = NONE /\
  local_ptrs_reserved bc sb /\
  FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) cap) ==>
  not_local_ptr c es.scopes xd /\ not_local_ptr bc (FEMPTY :: es.scopes) xd
Proof
  strip_tac >>
  `not_local_ptr bc (FEMPTY :: es.scopes) xd` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_not_live >>
     conj_tac >- (qexistsl [`id`,`cap`] >> simp[lookup_scopes_def]) >>
     qexists_tac `sb` >> simp[]) >>
  `bc.ce_imm_alloca = c.ce_imm_alloca` by
    fs[cenv_top_ext_def,compile_env_component_equality] >>
  fs[not_local_ptr_def,lookup_scopes_def] >>
  rpt strip_tac >>
  qpat_x_assum `cenv_top_ext _ _ _` (strip_assume_tac o REWRITE_RULE [cenv_top_ext_def]) >>
  rename1 `lookup_scopes name es.scopes = SOME ent` >>
  `FLOOKUP bc.ce_vars name = FLOOKUP c.ce_vars name` by
    (CCONTR_TAC >> res_tac >> gvs[]) >>
  metis_tac[]
QED
