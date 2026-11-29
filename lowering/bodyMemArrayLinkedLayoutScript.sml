(* MakeArray layout facts do not depend on the active source module. *)
Theory bodyMemArrayLinkedLayout
Ancestors
  bodyMemArrayLayout exprBodyPreProps typedMemoryCopy exprSimHypsDefs
  exprSimAggregateLayout exprSimAlloc exprLoweringProps vyperTypeInvariants
  vyperTypeSystem allocLimits list compileEnv

Theorem array_body_linked_layout:
  expr_body_pre_mods mods ce cx env (Builtin ann (MakeArray (SOME et) bnd) args) es ==>
  ?tv. ann = ArrayT et bnd /\ compatible_bound bnd (LENGTH args) /\
    evaluate_type (get_tenv cx) et = SOME tv /\
    evaluate_type (get_tenv cx) ann = SOME (ArrayTV tv bnd) /\
    0 < type_slot_size tv /\
    EVERY (\e. arg_type_fits (expr_type e) et) args /\
    type_memory_bytes ce et = type_memory_size tv /\
    type_memory_bytes ce ann = type_memory_size (ArrayTV tv bnd) /\
    (if (case bnd of Dynamic _ => T | _ => F) then 32 else 0) +
      LENGTH args * type_memory_size tv <= type_memory_bytes ce ann /\
    type_memory_bytes ce ann < dimword (:256)
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >> simp[env_consistent_def, env_context_consistent_def]) >>
  `!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
      type_memory_bytes ce ty = type_memory_size tv` by
    (rpt strip_tac >> irule typed_copy_memory_size >>
     qexists_tac `get_tenv cx` >> fs[expr_sim_inv_mods_def] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `type_memory_bytes ce ann < dimword (:256)` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [expr_body_pre_mods_def]) >>
     simp[alloc_limits_expr_def, type_alloc_ok_def, wordsTheory.dimword_def] >>
     decide_tac) >>
  gvs[cj 9 well_typed_expr_def, well_typed_builtin_app_def,
      well_formed_type_def, EVERY_MAP] >>
  Cases_on `evaluate_type (get_tenv cx) et` >>
  gvs[vyperValueTheory.evaluate_type_def] >>
  first_x_assum drule >> strip_tac >>
  Cases_on `bnd` >>
  gvs[vyperValueTheory.compatible_bound_def, type_memory_bytes_def] >> simp[]
QED
