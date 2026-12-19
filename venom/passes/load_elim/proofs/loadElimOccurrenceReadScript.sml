Theory loadElimOccurrenceRead
Ancestors
  loadElimOccurrence loadElimKeyReadOperational loadElimKeyRead
  codegenRel venomEffects venomMemDefs venomExecProofs venomState

Definition le_space_write_ranges_def:
  le_space_write_ranges space inst s =
    case space of
      AddrSp_Memory => source_memory_write_ranges inst s
    | AddrSp_Storage =>
        if inst.inst_opcode = SSTORE then
          (case eval_operand (HD inst.inst_operands) s of
             SOME k => [(w2n k,1)]
           | NONE => [])
        else [(0,dimword (:256))]
    | AddrSp_Transient =>
        if inst.inst_opcode = TSTORE then
          (case eval_operand (HD inst.inst_operands) s of
             SOME k => [(w2n k,1)]
           | NONE => [])
        else [(0,dimword (:256))]
    | _ => []
End

Definition le_occ_keeps_def:
  (le_occ_keeps ctx a (PhiOcc bb u v) <=> T) /\
  (le_occ_keeps ctx a (StepOcc bb n k u v) <=>
     !eff. effect_of_addr_space ctx.lctx_addr_space = SOME eff /\
           eff IN write_effects (EL n bb.bb_instructions).inst_opcode ==>
       (EL n bb.bb_instructions).inst_opcode <> INVOKE /\
       !off len.
         MEM (off,len)
           (le_space_write_ranges ctx.lctx_addr_space (EL n bb.bb_instructions) u) ==>
         regions_disjoint (off,len) (a,addr_space_word_scale ctx.lctx_addr_space))
End

(* Fixed-address reads ignore the bookkeeping changed at occurrence edges. *)
Theorem le_read_address_vars[simp]:
  le_read_address space a (s with vs_vars := vars) = le_read_address space a s
Proof
  Cases_on `space` >>
  simp[le_read_address_def, mload_def, sload_def, tload_def,
       read_memory_def, contract_storage_def, contract_transient_def]
QED

Theorem le_read_address_index[simp]:
  le_read_address space a (s with vs_inst_idx := n) = le_read_address space a s
Proof
  Cases_on `space` >>
  simp[le_read_address_def, mload_def, sload_def, tload_def,
       read_memory_def, contract_storage_def, contract_transient_def]
QED

Theorem le_read_address_phis:
  eval_phis s insts = OK t ==>
  le_read_address space a t = le_read_address space a s
Proof
  strip_tac >> drule eval_phis_only_updates_vs_vars >>
  disch_then SUBST1_TAC >> simp[]
QED

Theorem le_read_address_occ_after:
  le_read_address space a (le_occ_after e) =
  le_read_address space a (le_occ_post e)
Proof
  Cases_on `e` >> simp[le_occ_after_def, le_occ_post_def] >>
  IF_CASES_TAC >> simp[]
QED

Theorem le_calldata_read_occ:
  le_occ_valid C fn e ==>
  le_read_address AddrSp_Calldata a (le_occ_post e) =
  le_read_address AddrSp_Calldata a (le_occ_pre e)
Proof
  Cases_on `e` >>
  simp[le_occ_valid_def, le_occ_post_def, le_occ_pre_def] >>
  strip_tac
  >- (drule le_calldata_read_step >> simp[]) >>
  drule le_calldata_read_phis >> simp[]
QED

Theorem le_data_read_occ:
  le_occ_valid C fn e ==>
  le_read_address AddrSp_Data a (le_occ_post e) =
  le_read_address AddrSp_Data a (le_occ_pre e)
Proof
  Cases_on `e` >>
  simp[le_occ_valid_def, le_occ_post_def, le_occ_pre_def] >>
  strip_tac
  >- (drule le_data_read_step >> simp[]) >>
  drule le_data_read_phis >> simp[]
QED

Theorem le_phi_read_occ:
  le_occ_valid C fn (PhiOcc bb s t) ==>
  le_read_address space a (le_occ_post (PhiOcc bb s t)) =
  le_read_address space a (le_occ_pre (PhiOcc bb s t))
Proof
  simp[le_occ_valid_def, le_occ_post_def, le_occ_pre_def] >>
  strip_tac >> drule le_read_address_phis >> simp[]
QED

Theorem le_calldata_read_occ_after:
  le_occ_valid C fn e ==>
  le_read_address AddrSp_Calldata a (le_occ_after e) =
  le_read_address AddrSp_Calldata a (le_occ_pre e)
Proof
  rewrite_tac[le_read_address_occ_after] >>
  metis_tac[le_calldata_read_occ]
QED

Theorem le_data_read_occ_after:
  le_occ_valid C fn e ==>
  le_read_address AddrSp_Data a (le_occ_after e) =
  le_read_address AddrSp_Data a (le_occ_pre e)
Proof
  rewrite_tac[le_read_address_occ_after] >>
  metis_tac[le_data_read_occ]
QED

Theorem le_phi_read_occ_after:
  le_occ_valid C fn (PhiOcc bb s t) ==>
  le_read_address space a (le_occ_after (PhiOcc bb s t)) =
  le_read_address space a (le_occ_pre (PhiOcc bb s t))
Proof
  rewrite_tac[le_read_address_occ_after] >>
  metis_tac[le_phi_read_occ]
QED
