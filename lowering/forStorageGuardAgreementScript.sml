Theory forStorageGuardAgreement
Ancestors
  contractInvContextProps forIterCondition loweringPosts compileEnv vyperInterpreter

Theorem for_storage_guard_agrees:
  contract_inv mods exps ctx c cx ==>
  !tr slot tyv bd stmts len.
    (if for_rereads_length cx stmts then
       OPTION_MAP (λa. (a,len)) (storage_dynarray_source
         (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))))
     else NONE) =
    if array_iter_rereads_length c bd (slot_loc tr) stmts then
      SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),len)
    else NONE
Proof
  disch_then (assume_tac o GEN ``stmts:stmt list`` o
    MATCH_MP contract_inv_for_rereads_length) >>
  rpt gen_tac >> Cases_on `tr` >> Cases_on `bd` >>
  simp[storage_dynarray_source_def,array_iter_rereads_length_def,
       slot_loc_def,is_slot_addressed_def]
QED
