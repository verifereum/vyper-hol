Theory bodyCheckedLinkedSupportMods
Ancestors vyperTypeContractStaticMaps vyperTypeContract vyperAST alist

Theorem linked_main_structs_nonempty:
  check_contract mode layouts addr mods = SOME art /\ ALOOKUP mods src = SOME tops ==>
  !name. ~MEM (StructDecl name []) tops
Proof
  rpt strip_tac >>
  drule_all check_contract_toplevel_decl_MEM_checked >>
  simp[check_toplevel_decl_def]
QED
