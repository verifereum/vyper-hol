Theory loadElimOccurrenceRead
Ancestors
  loadElimOccurrence loadElimKeyReadOperational loadElimKeyRead
  loadElimNoWriteRead loadElimRetainedStore loadElimMemoryRel stepWriteFootprintBase
  loadElimConfiguredGeneration loadElimAssignSemantics
  loadElimTransferProvenance loadElimKeyShapeInvariant loadElimDefs
  passSharedProps venomWf venomInst
  codegenRel venomEffects venomMemDefs venomExecProofs venomState
  venomExecSemantics words list rich_list arithmetic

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
  (le_occ_keeps space a (PhiOcc bb u v) <=> T) /\
  (le_occ_keeps space a (StepOcc bb n k u v) <=>
     !eff. effect_of_addr_space space = SOME eff /\
           eff IN write_effects (EL n bb.bb_instructions).inst_opcode ==>
       (EL n bb.bb_instructions).inst_opcode <> INVOKE /\
       !off len.
         MEM (off,len) (le_space_write_ranges space (EL n bb.bb_instructions) u) ==>
         regions_disjoint (off,len) (a, addr_space_word_scale space))
End

Theorem le_occ_terminator_keeps:
  inst = EL n bb.bb_instructions /\ inst_wf inst /\
  is_terminator inst.inst_opcode /\ step_inst fuel C inst u = OK v /\
  ~v.vs_halted ==>
  le_occ_keeps space a (StepOcc bb n fuel u v) /\ le_occ_writes (StepOcc bb n fuel u v) = {}
Proof
  strip_tac >>
  `inst.inst_outputs = []` by metis_tac[terminator_no_outputs] >>
  PURE_REWRITE_TAC[le_occ_keeps_def, le_occ_writes_def,
    GSYM (ASSUME ``inst = EL n bb.bb_instructions``)] >>
  Cases_on `inst.inst_opcode` >> Cases_on `space` >>
  gvs[is_terminator_def, write_effects_def, empty_effects_def, effect_of_addr_space_def] >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_DRET, AllCaseEqs()] >>
  rpt strip_tac >> pairarg_tac >> gvs[]
QED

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

Theorem le_key_address_at_occ_after:
  le_key_address_at sites space key (le_occ_after q) =
  le_key_address_at sites space key (le_occ_post q)
Proof
  namedCases_on `key` ["op", "ml"] >> simp[le_key_address_at_def] >>
  Cases_on `op` >> simp[eval_operand_def, le_occ_after_lookup] >>
  Cases_on `q` >> simp[le_occ_after_def, le_occ_post_def, COND_RAND]
QED

Theorem le_occ_chain_kept_key_address:
  le_occ_chain u mid s /\ EVERY (le_occ_valid C fn) mid /\
  (!x. key = LK_Op (Var x) ==> EVERY (\q. x NOTIN le_occ_writes q) mid) /\
  (!ml aid. key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) ==>
    sites' aid = sites aid) ==>
  le_key_address_at sites' space key s = le_key_address_at sites space key u
Proof
  strip_tac >>
  namedCases_on `key` ["op", "ml"]
  >- (namedCases_on `op` ["lit", "x", "lab"] >>
      simp[le_key_address_at_def, eval_operand_def]
      >- metis_tac[le_occ_chain_lookup] >>
      metis_tac[le_occ_chain_labels]) >>
  irule le_key_address_at_same_location >> metis_tac[]
QED

Theorem le_occ_prefix_kept_key_address:
  le_occ_prefix C fn s0 (pre ++ g::mid) i s /\
  (!x. key = LK_Op (Var x) ==> EVERY (\q. x NOTIN le_occ_writes q) mid) /\
  (!ml aid. key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) ==>
    sites' aid = sites aid) ==>
  le_key_address_at sites' space key s = le_key_address_at sites space key (le_occ_after g)
Proof
  strip_tac >>
  `le_occ_chain (le_occ_after g) mid s` by
    (drule le_occ_prefix_chain >> simp[le_occ_chain_append, le_occ_chain_def] >> metis_tac[]) >>
  `EVERY (le_occ_valid C fn) mid` by
    (drule le_occ_prefix_valid >> simp[]) >>
  metis_tac[le_occ_chain_kept_key_address]
QED

Theorem le_occ_join_kept_key_address:
  h = (front ++ g :: mid) ++ PhiOcc join u p :: suffix /\
  le_occ_prefix C fn s0 h i s /\
  (!x. key = LK_Op (Var x) ==>
    EVERY (\q. x NOTIN le_occ_writes q) (mid ++ PhiOcc join u p :: suffix)) /\
  (!ml aid. key = LK_Loc ml /\ ml.ml_alloca = SOME (Allocation aid) ==>
    sites h s aid = sites (front ++ [g]) (le_occ_after g) aid /\
    sites (front ++ g :: mid) u aid = sites (front ++ [g]) (le_occ_after g) aid) /\
  le_key_address_at (sites (front ++ [g]) (le_occ_after g))
    space key (le_occ_after g) = SOME a ==>
  le_key_address_at (sites h s) space key s = SOME a /\
  le_key_address_at (sites (front ++ g :: mid) u) space key u = SOME a
Proof
  strip_tac >>
  `h = front ++ g :: (mid ++ PhiOcc join u p :: suffix)` by simp[] >>
  conj_tac
  >- (irule EQ_TRANS >> irule_at Any le_occ_prefix_kept_key_address >>
      qexistsl [`sites (front ++ [g]) (le_occ_after g)`, `s0`, `front`,
        `mid ++ PhiOcc join u p :: suffix`, `i`, `g`, `fn`, `C`] >>
      simp[] >> metis_tac[]) >>
  `le_occ_chain (le_occ_after g) mid u` by
    (drule le_occ_prefix_chain >>
     simp[le_occ_chain_append, le_occ_chain_def, le_occ_pre_def] >> metis_tac[]) >>
  `EVERY (le_occ_valid C fn) mid` by
    (drule le_occ_prefix_valid >> simp[]) >>
  irule EQ_TRANS >> irule_at Any le_occ_chain_kept_key_address >>
  qexistsl [`le_occ_after g`, `sites (front ++ [g]) (le_occ_after g)`, `mid`, `fn`, `C`] >>
  simp[] >> metis_tac[EVERY_APPEND]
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

Theorem le_configured_store_write_range:
  le_configured_context ctx /\
  ctx.lctx_config.lc_store = SOME inst.inst_opcode /\
  inst.inst_operands = [addr;value] /\
  MEM (off,len) (le_space_write_ranges ctx.lctx_addr_space inst s) ==>
  ?w. eval_operand addr s = SOME w /\
      off = w2n w /\ len = addr_space_word_scale ctx.lctx_addr_space
Proof
  strip_tac >> drule_all le_configured_store_opcode >>
  simp[] >> strip_tac >>
  gvs[le_space_write_ranges_def, source_memory_write_ranges_def,
      fixed_source_write_range_def, addr_space_word_scale_def] >>
  Cases_on `eval_operand addr s` >> fs[] >>
  Cases_on `eval_operand value s` >> fs[]
QED

Theorem le_configured_store_write_generation:
  le_configured_context ctx /\ inst_wf inst /\
  ctx.lctx_config.lc_store = SOME inst.inst_opcode /\
  MEM (a,len) (le_space_write_ranges ctx.lctx_addr_space inst s) ==>
  ?value. le_transfer_generates ctx inst
            (load_get_write_key ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space
              (normalize_operand ctx.lctx_dfg []) inst) value /\
    len = addr_space_word_scale ctx.lctx_addr_space /\ a < dimword (:256) /\
    eval_operand (HD inst.inst_operands) s = SOME (n2w a)
Proof
  strip_tac >>
  drule_all le_configured_store_opcode >> strip_tac >>
  `inst.inst_opcode IN {MSTORE; MSTORE8; SSTORE; TSTORE}` by gvs[] >>
  drule_all inst_wf_store_shape >> strip_tac >>
  drule_all le_configured_store_write_range >> strip_tac >>
  `inst.inst_opcode <> ctx.lctx_config.lc_load` by
    (strip_tac >> drule_all le_configured_load_opcode >> gvs[]) >>
  qexists_tac `op2` >> simp[le_transfer_generates_def, w2n_lt] >>
  metis_tac[]
QED

Triviality le_memory_read_disjoint_step:
  step_inst k C inst u = OK v /\ inst.inst_opcode <> INVOKE /\
  (!off len. MEM (off,len) (source_memory_write_ranges inst u) ==>
     regions_disjoint (off,len) (a,32)) ==>
  le_read_address AddrSp_Memory a v = le_read_address AddrSp_Memory a u
Proof
  strip_tac >> fs[step_inst_non_invoke] >>
  `read_memory a 32 v = read_memory a 32 u` by
    (irule LIST_EQ >> simp[read_memory_length] >> rpt strip_tac >>
     simp[read_memory_read_byte] >> irule step_inst_base_OK_byte_frame >>
     qexists_tac `inst` >> simp[] >> rpt strip_tac >>
     res_tac >> fs[regions_disjoint_def] >> decide_tac) >>
  fs[le_read_address_def, mload_def, read_memory_def]
QED

Triviality le_storage_or_transient_store_address:
  (inst.inst_opcode = SSTORE \/ inst.inst_opcode = TSTORE) /\
  step_inst k C inst u = OK v ==>
  ?addr value w. inst.inst_operands = [addr;value] /\ eval_operand addr u = SOME w
Proof
  strip_tac >> qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[Once step_inst_def] >>
  gvs[step_inst_base_opcode_eqs, exec_write2_def, AllCaseEqs(), PULL_EXISTS]
QED

Triviality le_occ_keep_step_read:
  le_occ_valid C fn e /\ le_occ_keeps space a e /\ a < dimword (:256) ==>
  le_read_address space a (le_occ_after e) =
  le_read_address space a (le_occ_pre e)
Proof
  namedCases_on `e` ["bb n k u v", "bb u v"] >>
  rewrite_tac[le_read_address_occ_after, le_occ_post_def, le_occ_pre_def] >>
  strip_tac
  >- suspend "step"
  >> fs[le_occ_valid_def] >> metis_tac[le_read_address_phis]
QED

Resume le_occ_keep_step_read[step]:
  qpat_x_assum `le_occ_valid _ _ _` mp_tac >>
  simp[le_occ_valid_def] >> strip_tac >>
  qabbrev_tac `inst = EL n bb.bb_instructions` >>
  Cases_on `space` >>
  fs[le_occ_keeps_def, effect_of_addr_space_def, Excl "le_read_address_spaces"] >| [
    suspend "memory",
    suspend "storage",
    suspend "transient",
    metis_tac[le_calldata_read_step],
    simp[le_read_address_def],
    metis_tac[le_data_read_step],
    simp[le_read_address_def],
    simp[le_read_address_def]
  ]
QED

Resume le_occ_keep_step_read[memory]:
  Cases_on `Eff_MEMORY IN write_effects inst.inst_opcode`
  >- (irule le_memory_read_disjoint_step >> qexistsl [`C`, `inst`, `k`] >>
      fs[le_space_write_ranges_def, addr_space_word_scale_def]) >>
  metis_tac[le_memory_read_no_write_step]
QED

Resume le_occ_keep_step_read[storage]:
  Cases_on `Eff_STORAGE IN write_effects inst.inst_opcode`
  >- (Cases_on `inst.inst_opcode = SSTORE`
      >- (drule_at (Pat `step_inst _ _ _ _ = OK _`) le_storage_or_transient_store_address >>
          simp[Excl "le_read_address_spaces"] >> strip_tac >>
          match_mp_tac (Q.INST [`ctx` |-> `C`, `inst` |-> `inst`, `fuel` |-> `k`,
            `addr` |-> `addr`, `value` |-> `value`, `w` |-> `w`]
            le_store_read_disjoint_step) >>
          fs[le_space_write_ranges_def, addr_space_word_scale_def, regions_disjoint_def] >>
          decide_tac) >>
      fs[le_space_write_ranges_def, addr_space_word_scale_def, regions_disjoint_def] >>
      decide_tac) >>
  metis_tac[le_storage_read_no_write_step]
QED

Resume le_occ_keep_step_read[transient]:
  Cases_on `Eff_TRANSIENT IN write_effects inst.inst_opcode`
  >- (Cases_on `inst.inst_opcode = TSTORE`
      >- (drule_at (Pat `step_inst _ _ _ _ = OK _`) le_storage_or_transient_store_address >>
          simp[Excl "le_read_address_spaces"] >> strip_tac >>
          match_mp_tac (Q.INST [`ctx` |-> `C`, `inst` |-> `inst`, `fuel` |-> `k`,
            `addr` |-> `addr`, `value` |-> `value`, `w` |-> `w`]
            le_store_read_disjoint_step) >>
          fs[le_space_write_ranges_def, addr_space_word_scale_def, regions_disjoint_def] >>
          decide_tac) >>
      fs[le_space_write_ranges_def, addr_space_word_scale_def, regions_disjoint_def] >>
      decide_tac) >>
  metis_tac[le_transient_read_no_write_step]
QED

Finalise le_occ_keep_step_read

Theorem le_occ_chain_end:
  !es u v. le_occ_chain u es v /\ es <> [] ==>
  v = le_occ_after (LAST es)
Proof
  Induct >> simp[le_occ_chain_def] >> Cases_on `es` >>
  simp[le_occ_chain_def] >> metis_tac[le_occ_chain_def]
QED

Triviality le_occ_chain_keeps_read:
  !es u v. le_occ_chain u es v /\ EVERY (le_occ_valid C fn) es /\
  EVERY (le_occ_keeps space a) es /\ a < dimword (:256) ==>
  le_read_address space a v = le_read_address space a u
Proof
  Induct >> simp[le_occ_chain_def] >> metis_tac[le_occ_keep_step_read]
QED

Theorem le_occ_keeps_read:
  le_occ_prefix C fn s0 (pre ++ rest ++ ext) i s /\ pre <> [] /\ a < dimword (:256) /\
  EVERY (le_occ_keeps space a) rest ==>
  le_read_address space a (le_occ_after (LAST (pre ++ rest))) =
  le_read_address space a (le_occ_after (LAST pre))
Proof
  strip_tac >>
  drule le_occ_prefix_chain >>
  PURE_REWRITE_TAC[APPEND_ASSOC, le_occ_chain_append] >>
  disch_then (qx_choose_then `u` (CONJUNCTS_THEN2
    (qx_choose_then `v` strip_assume_tac) assume_tac)) >>
  `le_occ_chain s0 (pre ++ rest) u` by metis_tac[le_occ_chain_append] >>
  drule le_occ_prefix_valid >> simp[] >> strip_tac >>
  `le_occ_after (LAST pre) = v` by metis_tac[le_occ_chain_end] >>
  `le_occ_after (LAST (pre ++ rest)) = u` by
    (sym_tac >> irule le_occ_chain_end >> simp[] >> metis_tac[]) >>
  metis_tac[le_occ_chain_keeps_read]
QED

Theorem le_occ_join_keeps_read:
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\
  a < dimword (:256) /\ EVERY (le_occ_keeps space a) (PhiOcc bb u p :: suffix) ==>
  le_read_address space a s = le_read_address space a u
Proof
  strip_tac >>
  `le_occ_chain u (PhiOcc bb u p :: suffix) s` by
    (drule le_occ_prefix_chain >> simp[le_occ_chain_append, le_occ_chain_def, le_occ_pre_def]) >>
  `EVERY (le_occ_valid C fn) (PhiOcc bb u p :: suffix)` by
    (drule le_occ_prefix_valid >> simp[]) >>
  metis_tac[le_occ_chain_keeps_read]
QED
