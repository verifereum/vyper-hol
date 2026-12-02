(* Lookup boundary for a flat prepared storage-copy buffer. *)
Theory storageBufferLookup
Ancestors
  bodyMemAssignTopCopySem storageCopyLive stmtSimStoreCopy venomState words list

Theorem storage_buffer_lookup:
  w2n k+n <= dimword (:256) ==>
  lookup_storage q
    (if tr then contract_transient (store_copy_prefix LocTransient p k s n)
     else contract_storage (store_copy_prefix LocStorage p k s n)) =
  if w2n k <= w2n q /\ w2n q < w2n k+n then
    mload (w2n (p+n2w (w2n q-w2n k)*32w)) s
  else lookup_storage q (if tr then contract_transient s else contract_storage s)
Proof
  strip_tac >>
  Cases_on `tr` >>
  simp[store_copy_prefix_def, topcopy_backend_fold, contract_transient_def,
       contract_storage_def, vfmStateTheory.lookup_account_def,
       combinTheory.APPLY_UPDATE_THM, copy_fold_region]
QED
