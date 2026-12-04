Theory bodyFullForArrayItemReserved
Ancestors
  loweringPosts compileEnv loweringStateRelDefs vyperState venomState finite_map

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
