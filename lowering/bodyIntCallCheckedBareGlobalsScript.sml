Theory bodyIntCallCheckedBareGlobals
Ancestors
  vyperTypeContractStaticMaps finite_map

(* Assignability can depend on the mode, but the selected immutable also
   has a row in the ordinary bare-global map built for runtime. *)
Theorem artifact_assignable_bare_global_lookup:
  contract_namespaces_ok mode mods /\
  FLOOKUP (build_contract_type_artifact mode mods).cta_bare_global_assignable
    (sid,id) = SOME ty ==>
  FLOOKUP (build_contract_type_artifact F mods).cta_bare_globals
    (sid,id) = SOME ty
Proof
  strip_tac >>
  drule_all_then strip_assume_tac build_contract_type_artifact_bare_global_assignable_sound >>
  `contract_namespaces_ok F mods` by
    (Cases_on `mode` >> fs[contract_namespaces_ok_deploy_implies_runtime]) >>
  irule build_contract_type_artifact_bare_globals_complete >>
  metis_tac[]
QED
