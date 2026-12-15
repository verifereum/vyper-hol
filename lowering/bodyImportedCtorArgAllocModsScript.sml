(* Allocation bounds for the internal packages selected by deployment lowering. *)
Theory bodyImportedCtorArgAllocMods
Ancestors
  compileUnit list

Theorem selected_imported_ctor_alloc_mods:
  lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode = SOME unit /\
  classify_functions_unit mods exps = (exts, int_fns, fb, ctor, imp_ctors) /\
  MEM f (order_internals_unit
    (deploy_internal_order_unit ctor (int_fns ++ imp_ctors))
    (int_fns ++ imp_ctors)) ==>
  fn_allocs_ok_unit mods f
Proof
  strip_tac >>
  qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
  simp[lower_vyper_deploy_unit_mods_def, AllCaseEqs(), EVERY_APPEND, EVERY_MEM] >>
  metis_tac[]
QED
