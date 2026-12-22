(* Expose the return-buffer allocation floor to a linked outcome's post. *)
Theory bodyFullReturnBufAllocas
Ancestors
  bodyFullShared gasOutcomeFullBindMods

Theorem gas_outcome_full_mods_use_return_buf_allocas:
  return_buf_frame d cenv sa s /\ return_buf_sep d cenv es s ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source (es,s,G,tn)
    (\H res ee G' tn' t.
      (!bw capacity. d = SOME (bw,capacity) ==>
         allocas_from (w2n bw + capacity) t) ==> Q H res ee G' tn' t) R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q R
Proof
  rpt strip_tac >>
  drule_all_then assume_tac gas_outcome_full_mods_return_buf_allocas >>
  irule gas_outcome_full_mods_post_mono >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ (\H res ee G tn t. _ /\ _) _`
    (irule_at Any) >> simp[]
QED
