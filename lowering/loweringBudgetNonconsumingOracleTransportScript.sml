Theory loweringBudgetNonconsumingOracleTransport
Ancestors
  venomExecSemantics venomState oracleStateProps opcodeClass ptrSafeRun list
  loweringBudgetFrameOracleTransport dftCommutation memSafeRun ptrDiscipline
  fragExec fragGasOrigin fragGasPathPtr fragGasOriginPtr gasEvents
  ctxLookupAgreeHelpers venomInst fragGasPath fragGasPathMem fragGasMode decodeStopReach
  decodeAbortBlock[qualified]

Theorem pack_dret_dynamic_outcomes_update:
  !pairs cursor s ptrs fc t os.
    pack_dret_dynamic cursor pairs s = (ptrs,fc,t) ==>
    pack_dret_dynamic cursor pairs (s with vs_outcomes := os) =
      (ptrs,fc,t with vs_outcomes := os)
Proof
  Induct >> simp[pack_dret_dynamic_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[pack_dret_dynamic_def, mcopy_def, write_memory_with_expansion_def] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule >> disch_then (qspec_then `os` mp_tac) >> simp[]
QED

val _ = augment_srw_ss [rewrites
  [operand_outcomes_update, eval_operands_outcomes_update,
   one_phi_outcomes_update, active_inst_outcomes_update,
   state_operations_outcomes_update, lookup_var_outcomes_update,
   step_prov_outcomes_update, entry_prov_outcomes_update,
   entry_taint_outcomes_update, write_ranges_outcomes_update,
   read_ranges_outcomes_update, ghost_components_outcomes_update,
   taint_parts_outcomes_update, ptr_predicates_outcomes_update,
   memory_checks_outcomes_update]];

Theorem exec_pure1_outcomes_update[local]:
  exec_pure1 f inst (s with vs_outcomes := os) =
  map_result_state (\t. t with vs_outcomes := os) (exec_pure1 f inst s)
Proof
  simp[exec_pure1_def] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[map_result_state_def])
QED

Theorem exec_pure2_outcomes_update[local]:
  exec_pure2 f inst (s with vs_outcomes := os) =
  map_result_state (\t. t with vs_outcomes := os) (exec_pure2 f inst s)
Proof
  simp[exec_pure2_def] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[map_result_state_def])
QED

Theorem exec_pure3_outcomes_update[local]:
  exec_pure3 f inst (s with vs_outcomes := os) =
  map_result_state (\t. t with vs_outcomes := os) (exec_pure3 f inst s)
Proof
  simp[exec_pure3_def] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[map_result_state_def])
QED

Theorem exec_read0_outcomes_update[local]:
  (!s os. f (s with vs_outcomes := os) = f s) ==>
  exec_read0 f inst (s with vs_outcomes := os) =
  map_result_state (\t. t with vs_outcomes := os) (exec_read0 f inst s)
Proof
  strip_tac >> simp[exec_read0_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[map_result_state_def])
QED

Theorem exec_read1_outcomes_update[local]:
  (!v s os. f v (s with vs_outcomes := os) = f v s) ==>
  exec_read1 f inst (s with vs_outcomes := os) =
  map_result_state (\t. t with vs_outcomes := os) (exec_read1 f inst s)
Proof
  strip_tac >> simp[exec_read1_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[map_result_state_def])
QED

Theorem exec_write2_outcomes_update[local]:
  (!v w s os. f v w (s with vs_outcomes := os) = (f v w s with vs_outcomes := os)) ==>
  exec_write2 f inst (s with vs_outcomes := os) =
  map_result_state (\t. t with vs_outcomes := os) (exec_write2 f inst s)
Proof
  strip_tac >> simp[exec_write2_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[map_result_state_def])
QED

Theorem exec_gas_outcomes_update[local]:
  exec_gas inst (s with vs_outcomes := os) =
  map_result_state (\t. t with vs_outcomes := os) (exec_gas inst s)
Proof
  simp[exec_gas_def] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[map_result_state_def])
QED

Theorem exec_alloca_outcomes_update[local]:
  exec_alloca inst (s with vs_outcomes := os) n =
  map_result_state (\t. t with vs_outcomes := os) (exec_alloca inst s n)
Proof
  simp[exec_alloca_def] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[map_result_state_def])
QED

(* map_result_state pushed through the case and if shapes of step_inst. *)
val map_result_rands =
 let
  val project = ``\r:exec_result. map_result_state f r``
  fun through ty = BETA_RULE (ISPEC project (TypeBase.case_rand_of ty))
 in
  map through [``:'a list``, ``:'a option``, ``:'a # 'b``, ``:operand``] @
  [BETA_RULE (PART_MATCH (rator o lhs) COND_RAND project)]
 end;

(* Select the checked dispatch equation for the case split's opcode. *)
fun outcomes_opcode_tac eq =
  PURE_ONCE_REWRITE_TAC [MATCH_MP (valOf (List.find
    (fn th => aconv (rhs (fst (dest_imp (snd (strip_forall (concl th))))))
                    (rhs (concl eq)))
    (CONJUNCTS step_inst_base_opcode_eqs))) eq];

Theorem step_inst_base_outcomes_update[local]:
  ~MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE] ==>
  step_inst_base inst (s with vs_outcomes := os) =
  map_result_state (\t. t with vs_outcomes := os) (step_inst_base inst s)
Proof
  strip_tac >> Cases_on `inst.inst_opcode` >> gvs[] >>
  qpat_assum `inst.inst_opcode = _` outcomes_opcode_tac >>
  simp[exec_pure1_outcomes_update, exec_pure2_outcomes_update,
       exec_pure3_outcomes_update, exec_gas_outcomes_update, exec_alloca_outcomes_update] >>
  all_tac
  >>~- ([`exec_read0 _ _ _ = _`], irule exec_read0_outcomes_update >> simp[])
  >>~- ([`exec_read1 _ _ _ = _`], irule exec_read1_outcomes_update >> simp[])
  >>~- ([`exec_write2 _ _ _ = _`], irule exec_write2_outcomes_update >> simp[]) >>
  all_tac
  >~ [`inst.inst_opcode = DRET`] >- suspend "dret"
  >~ [`inst.inst_opcode = SSTORE`] >- suspend "sstore"
  >~ [`inst.inst_opcode = TSTORE`] >- suspend "tstore" >>
  CONV_TAC (REDEPTH_CONV patternMatchesLib.PMATCH_ELIM_CONV) >>
  simp_tac bool_ss (map_result_state_def :: map_result_rands) >>
  simp[halt_state_def, revert_state_def, set_returndata_def]
QED
Resume step_inst_base_outcomes_update[dret]:
  `!(pairs:(bytes32 # bytes32) list) cursor st.
     pack_dret_dynamic cursor pairs (st with vs_outcomes := os) =
     (FST (pack_dret_dynamic cursor pairs st),
      FST (SND (pack_dret_dynamic cursor pairs st)),
      SND (SND (pack_dret_dynamic cursor pairs st)) with vs_outcomes := os)` by
    (rpt gen_tac >> irule pack_dret_dynamic_outcomes_update >> simp[]) >>
  pop_assum (simp o single) >>
  CONV_TAC (REDEPTH_CONV patternMatchesLib.PMATCH_ELIM_CONV) >>
  simp_tac bool_ss (map_result_state_def :: pairTheory.ELIM_UNCURRY ::
                   map_result_rands) >>
  simp[]
QED
Resume step_inst_base_outcomes_update[sstore]:
  IF_CASES_TAC >> simp[map_result_state_def, exec_write2_outcomes_update]
QED
Resume step_inst_base_outcomes_update[tstore]:
  IF_CASES_TAC >> simp[map_result_state_def, exec_write2_outcomes_update]
QED
Finalise step_inst_base_outcomes_update[local]

Theorem step_inst_outcomes_update:
  ~MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE] ==>
  step_inst fuel ctx inst (s with vs_outcomes := os) =
  map_result_state (\t. t with vs_outcomes := os) (step_inst fuel ctx inst s)
Proof
  strip_tac >>
  `inst.inst_opcode <> INVOKE` by gvs[] >>
  simp[Once step_inst_def, step_inst_base_outcomes_update] >>
  simp[Once step_inst_def]
QED

Theorem nonconsuming_step_outcomes_update:
  !fuel ctx i s t os.
    i.inst_opcode <> INVOKE /\
    ~MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
    step_inst fuel ctx i s = OK t ==>
    step_inst fuel ctx i (s with vs_outcomes := os) =
      OK (t with vs_outcomes := os)
Proof
  rpt strip_tac >> gvs[step_inst_outcomes_update, map_result_state_def]
QED

Theorem intret_outcomes_update:
  !fuel ctx i s ret t os.
    step_inst fuel ctx i s = IntRet ret t ==>
    step_inst fuel ctx i (s with vs_outcomes := os) =
      IntRet ret (t with vs_outcomes := os)
Proof
  rpt gen_tac >> strip_tac >>
  `i.inst_opcode <> INVOKE` by metis_tac[step_inst_intret_not_invoke] >>
  `step_inst_base i s = IntRet ret t` by gvs[Once step_inst_def] >>
  drule step_inst_base_intret_opcodes >> strip_tac >>
  gvs[step_inst_outcomes_update, map_result_state_def]
QED

Theorem ghost_step_outcomes_update:
  ~MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE] ==>
  ghost_step F fuel ctx PG G tn inst (s with vs_outcomes := os) =
    ghost_step F fuel ctx PG G tn inst s
Proof
  strip_tac >> simp[ghost_step_def, step_inst_outcomes_update] >>
  Cases_on `step_inst fuel ctx inst s` >>
  gvs[MEM, dftCommutationTheory.map_result_state_def,
       step_prov_outcomes_update, step_taint_noncall_outcomes_update]
QED

Theorem ptr_inst_ok_outcomes_update:
  ~MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE] ==>
  ptr_inst_ok D lo fuel ctx fn G tn inst (s with vs_outcomes := os) =
    ptr_inst_ok D lo fuel ctx fn G tn inst s
Proof
  strip_tac >>
  simp[ptr_inst_ok_def, ptr_predicates_outcomes_update, step_inst_outcomes_update] >>
  Cases_on `step_inst fuel ctx inst s` >>
  gvs[MEM, dftCommutationTheory.map_result_state_def,
       step_taint_noncall_outcomes_update, ret_taint_def,
       operand_outcomes_update, eval_operands_outcomes_update]
QED

Triviality decode_abort_prefix_overwrite_outcomes:
  decode_abort_prefix_at bb s ==> decode_abort_prefix_at bb (s with vs_outcomes := os)
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`move` |-> `\s. s with vs_outcomes := os`]
    decodeAbortDefsTheory.decode_abort_prefix_at_state_map)) >>
  impl_tac
  >- (simp[decodeAbortDefsTheory.decode_fault_at_def, update_var_def, venom_state_fupdcanon] >>
      rpt gen_tac >> strip_tac >>
      `~MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]` by
        fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def] >>
      simp[step_inst_base_outcomes_update, map_result_state_def]) >>
  disch_then (qspecl_then [`bb`, `s`] mp_tac) >> simp[]
QED

Theorem decode_abort_prefix_outcomes_update:
  decode_abort_prefix_at bb (s with vs_outcomes := os) <=> decode_abort_prefix_at bb s
Proof
  eq_tac >- (
    mp_tac (Q.INST [`s` |-> `s with vs_outcomes := os`,
      `os` |-> `s.vs_outcomes`] decode_abort_prefix_overwrite_outcomes) >> simp[]) >>
  metis_tac[decode_abort_prefix_overwrite_outcomes]
QED

Theorem decode_read_at_outcomes_update:
  decode_read_at fn inst (s with vs_outcomes := os) <=> decode_read_at fn inst s
Proof
  simp[decodeAbortDefsTheory.decode_read_at_def, decode_abort_prefix_outcomes_update]
QED

Theorem decode_stop_outcomes_update:
  decode_stop G tn fn (s with vs_outcomes := os) <=> decode_stop G tn fn s
Proof
  simp[decode_stop_def, decode_prefix_reloc_ok_def,
       decodeAbortDefsTheory.in_decode_abort_prefix_def, decode_abort_prefix_outcomes_update]
QED

Theorem ptr_safe_outcomes_update:
  (!D lo fuel ctx fn PG G tn inst s os.
    ~MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE] ==>
    ptr_safe_step F D lo fuel ctx fn PG G tn inst (s with vs_outcomes := os) =
      ptr_safe_step F D lo fuel ctx fn PG G tn inst s) /\
  (!D lo fuel ctx fn PG G tn bb s.
    EVERY (\inst. ~MEM inst.inst_opcode
      [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) (fn_insts fn) /\
    EVERY (\inst. ~MEM inst.inst_opcode
      [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) bb.bb_instructions ==>
    !os. ptr_safe_block F D lo fuel ctx fn PG G tn bb (s with vs_outcomes := os) =
      ptr_safe_block F D lo fuel ctx fn PG G tn bb s) /\
  (!D lo fuel ctx fn PG G tn s.
    EVERY (\inst. ~MEM inst.inst_opcode
      [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) (fn_insts fn) ==>
    !os. ptr_safe_blocks F D lo fuel ctx fn PG G tn (s with vs_outcomes := os) =
      ptr_safe_blocks F D lo fuel ctx fn PG G tn s)
Proof
  qabbrev_tac `retaint = F` >>
  qpat_x_assum `Abbrev (retaint = F)` kall_tac >>
  qspec_tac (`retaint`, `retaint`) >> CONV_TAC (TOP_DEPTH_CONV FORALL_AND_CONV) >>
  ho_match_mp_tac ptr_safe_defs_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      simp[ptr_safe_step_def, ptr_inst_ok_outcomes_update])
  >- (rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
      once_rewrite_tac[ptr_safe_block_def] >> simp[decode_stop_outcomes_update] >>
      Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
      rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
      `~MEM inst.inst_opcode
        [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]` by
        (drule_all EVERY_get_instruction >> simp[]) >>
      Cases_on `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
                decode_stop G tn fn s` >>
      gvs[ptr_inst_ok_outcomes_update, step_inst_outcomes_update] >>
      Cases_on `step_inst fuel ctx inst s` >>
      gvs[ghost_step_def, step_inst_outcomes_update,
          dftCommutationTheory.map_result_state_def,
          step_prov_outcomes_update, mode_step_taint_noncall_outcomes_update] >>
      Cases_on `is_terminator inst.inst_opcode` >> simp[]
      >>~- ([`OK s1`], Cases_on `s1.vs_halted` >>
        gvs[venom_state_fupdcanon, entry_prov_outcomes_update,
            entry_taint_outcomes_update]) >>
      gvs[venom_state_fupdcanon, entry_prov_outcomes_update,
          entry_taint_outcomes_update]) >>
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  Cases_on `fuel` >> once_rewrite_tac[ptr_safe_blocks_def] >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `EVERY (\inst. ~MEM inst.inst_opcode
      [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) bb.bb_instructions` by
    (drule_all EVERY_fn_lookup_block >> simp[]) >>
  simp[eval_phis_outcomes_update] >> Cases_on `eval_phis s bb.bb_instructions` >>
  gvs[map_result_state_def, venom_state_fupdcanon]
QED

Theorem exit_result_outcomes_update:
  exit_result (map_result_state (\t. t with vs_outcomes := os) r) =
    exit_result r
Proof
  Cases_on `r` >> simp[exit_result_def, map_result_state_def]
QED

val _ = augment_srw_ss [rewrites [exit_result_outcomes_update]];

Theorem gas_origin_edge_outcomes_update_at[local]:
  (!bb i. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i ==> ~MEM i.inst_opcode
      [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) /\
  gas_origin_edge memory explicit ctx fn s marks r ==>
  gas_origin_edge memory explicit ctx fn (s with vs_outcomes := os) marks
    (map_result_state (\t. t with vs_outcomes := os) r)
Proof
  rewrite_tac[gas_origin_edge_def] >> strip_tac >>
  rename1 `lookup_block s.vs_current_bb _ = SOME blk` >>
  rename1 `step_inst fl _ ins s = mid` >>
  `~MEM ins.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]` by
    metis_tac[] >>
  `step_inst fl ctx ins (s with vs_outcomes := os) =
    map_result_state (\t. t with vs_outcomes := os) mid` by
    simp[step_inst_outcomes_update] >>
  `ins.inst_opcode <> INVOKE` by fs[MEM] >>
  `memory ==> revert_forward_at blk s.vs_inst_idx \/
    MEM ins.inst_opcode [MLOAD; ILOAD; SHA3] /\
    decode_abort_prefix_at blk (s with vs_outcomes := os) \/
    mem_safe_step fl ctx ins (s with vs_outcomes := os)` by
    (Cases_on `memory` >>
     gvs[mem_safe_step_outcomes_update, decode_abort_prefix_outcomes_update]) >>
  gvs[]
  >- (qexists_tac `fl` >> simp[gas_events_step_outcomes_update, map_result_state_def])
  >- (qexists_tac `fl` >> simp[gas_events_step_outcomes_update, map_result_state_def])
  >- (qexists_tac `fl` >>
      simp[gas_events_step_outcomes_update, eval_phis_outcomes_update,
           map_result_state_def])
  >- (qexists_tac `fl` >>
      simp[gas_events_step_outcomes_update, jump_to_def, map_result_state_def] >>
      metis_tac[]) >>
  qexists_tac `fl` >> simp[gas_events_step_outcomes_update]
QED

Theorem gas_origin_edge_outcomes_update:
  EVERY (\i. ~MEM i.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) (fn_insts fn) /\
  gas_origin_edge memory explicit ctx fn s marks r ==>
  gas_origin_edge memory explicit ctx fn (s with vs_outcomes := os) marks
    (map_result_state (\t. t with vs_outcomes := os) r)
Proof
  strip_tac >> irule gas_origin_edge_outcomes_update_at >> asm_rewrite_tac[] >> rpt strip_tac >>
  imp_res_tac EVERY_fn_lookup_block >> imp_res_tac EVERY_get_instruction >> fs[]
QED

Theorem gas_origin_path_outcomes_update:
  EVERY (\i. ~MEM i.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) (fn_insts fn) ==>
  !s marks r. gas_origin_path memory explicit ctx fn s marks r ==>
  gas_origin_path memory explicit ctx fn (s with vs_outcomes := os) marks
    (map_result_state (\t. t with vs_outcomes := os) r)
Proof
  strip_tac >>
  qsuff_tac `!memory' explicit' ctx' fn' s marks r.
    gas_origin_path memory' explicit' ctx' fn' s marks r ==>
    memory' = memory /\ explicit' = explicit /\ ctx' = ctx /\ fn' = fn ==>
    gas_origin_path memory explicit ctx fn (s with vs_outcomes := os) marks
      (map_result_state (\t. t with vs_outcomes := os) r)`
  >- metis_tac[] >>
  ho_match_mp_tac gas_origin_path_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[]
  >- (simp[map_result_state_def] >> irule (cj 1 gas_origin_path_rules) >> simp[])
  >- (drule_all (SRULE [] gas_origin_edge_outcomes_update) >>
      simp[map_result_state_def] >> metis_tac[cj 2 gas_origin_path_rules]) >>
  drule_all (SRULE [] gas_origin_edge_outcomes_update) >> strip_tac >>
  metis_tac[cj 3 gas_origin_path_rules, exit_result_outcomes_update]
QED

Theorem gas_path_ptr_edge_outcomes_update_at[local]:
  (!bb i. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i ==> ~MEM i.inst_opcode
      [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) /\
  gas_path_ptr_edge F D lo ctx fn PG G tn s n G' tn' r ==>
  gas_path_ptr_edge F D lo ctx fn PG G tn (s with vs_outcomes := os) n G' tn'
    (map_result_state (\t. t with vs_outcomes := os) r)
Proof
  rewrite_tac[gas_path_ptr_edge_def] >> strip_tac >>
  rename1 `lookup_block s.vs_current_bb _ = SOME blk` >>
  rename1 `step_inst fl _ ins s = mid` >>
  `~MEM ins.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]` by
    metis_tac[] >>
  `step_inst fl ctx ins (s with vs_outcomes := os) =
    map_result_state (\t. t with vs_outcomes := os) mid` by
    simp[step_inst_outcomes_update] >>
  `ins.inst_opcode <> INVOKE` by fs[MEM] >>
  `ptr_safe_step F D lo fl ctx fn PG G tn ins (s with vs_outcomes := os)` by
    simp[cj 1 ptr_safe_outcomes_update] >>
  `gas_count_step fl ctx ins (s with vs_outcomes := os) =
    gas_count_step fl ctx ins s` by
    metis_tac[cj 1 gas_events_length, gas_events_step_outcomes_update] >>
  gvs[]
  >- (qexists_tac `fl` >> simp[ghost_step_outcomes_update, map_result_state_def])
  >- (qexists_tac `fl` >> simp[map_result_state_def])
  >- (qexists_tac `fl` >>
      simp[eval_phis_outcomes_update, map_result_state_def,
           entry_prov_outcomes_update, entry_taint_outcomes_update])
  >- (qexists_tac `fl` >> simp[jump_to_def, map_result_state_def] >> metis_tac[]) >>
  qexists_tac `fl` >> simp[]
QED

Theorem gas_path_ptr_edge_outcomes_update:
  EVERY (\i. ~MEM i.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) (fn_insts fn) /\
  gas_path_ptr_edge F D lo ctx fn PG G tn s n G' tn' r ==>
  gas_path_ptr_edge F D lo ctx fn PG G tn (s with vs_outcomes := os) n G' tn'
    (map_result_state (\t. t with vs_outcomes := os) r)
Proof
  strip_tac >> irule gas_path_ptr_edge_outcomes_update_at >> asm_rewrite_tac[] >> rpt strip_tac >>
  imp_res_tac EVERY_fn_lookup_block >> imp_res_tac EVERY_get_instruction >> fs[]
QED

Theorem gas_origin_ptr_edge_outcomes_update_at:
  (!bb i. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i ==> ~MEM i.inst_opcode
      [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) /\
  gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (r,G',tn') ==>
  gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG)
    (s with vs_outcomes := os,G,tn) marks
    (map_result_state (\t. t with vs_outcomes := os) r,G',tn')
Proof
  simp[gas_origin_ptr_edge_def] >> strip_tac >>
  conj_tac >- metis_tac[SRULE [] gas_origin_edge_outcomes_update_at] >>
  metis_tac[SRULE [] gas_path_ptr_edge_outcomes_update_at]
QED

Theorem gas_origin_ptr_edge_outcomes_update:
  EVERY (\i. ~MEM i.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) (fn_insts fn) /\
  gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (r,G',tn') ==>
  gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG)
    (s with vs_outcomes := os,G,tn) marks
    (map_result_state (\t. t with vs_outcomes := os) r,G',tn')
Proof
  strip_tac >> irule gas_origin_ptr_edge_outcomes_update_at >> asm_rewrite_tac[] >> rpt strip_tac >>
  imp_res_tac EVERY_fn_lookup_block >> imp_res_tac EVERY_get_instruction >> fs[]
QED

Theorem decode_abort_block_outcomes_update[local]:
  !remaining bb s G tn.
    remaining = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    decode_abort_prefix_at bb s /\
    EVERY (\i. ~MEM i.inst_opcode
      [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) bb.bb_instructions ==>
    exec_block fuel ctx bb (s with vs_outcomes := os) =
      map_result_state (\t. t with vs_outcomes := os) (exec_block fuel ctx bb s) /\
    ghost_block F fuel ctx fn PG G tn bb (s with vs_outcomes := os) =
      ghost_block F fuel ctx fn PG G tn bb s
Proof
  completeInduct_on `remaining` >> rpt gen_tac >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >>
  once_rewrite_tac[exec_block_def, ghost_block_def] >> simp[map_result_state_def] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `~MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]` by
    (drule_all EVERY_get_instruction >> simp[]) >>
  drule_all decode_abort_prefix_step >> strip_tac >>
  simp[step_inst_outcomes_update, ghost_step_outcomes_update] >>
  Cases_on `step_inst fuel ctx inst s` >>
  simp[map_result_state_def, venom_state_fupdcanon] >>
  rename1 `step_inst fuel ctx inst s = OK mid` >>
  `decode_abort_prefix_at bb (mid with vs_inst_idx := SUC s.vs_inst_idx)` by
    metis_tac[] >>
  `LENGTH bb.bb_instructions - SUC s.vs_inst_idx < remaining` by
    (fs[get_instruction_def] >> decide_tac) >>
  qpat_x_assum `!m. m < remaining ==> _`
    (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  simp[] >> disch_then (qspecl_then [`bb`, `mid with vs_inst_idx := SUC s.vs_inst_idx`,
    `FST (ghost_step F fuel ctx PG G tn inst s)`, `SND (ghost_step F fuel ctx PG G tn inst s)`]
    mp_tac) >> fs[venom_state_fupdcanon]
QED

Theorem gas_origin_ptr_stop_outcomes_update[local]:
  EVERY (\i. ~MEM i.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) (fn_insts fn) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_stop G tn fn s /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  gas_path ctx fn s 0 (Abort Revert_abort post) /\
  run_from fuel ctx fn s = Abort Revert_abort post /\
  ghost_run F fuel ctx fn PG G tn s = (G',tn') ==>
  gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
    (s with vs_outcomes := os,G,tn) [] (Abort Revert_abort (post with vs_outcomes := os),G',tn')
Proof
  strip_tac >> drule_all decode_stop_at_block >> strip_tac >>
  `exec_block fuel ctx bb s = Abort Revert_abort post` by
    (drule decodeAbortBlockTheory.decode_abort_prefix_exec_block >>
     disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
     qpat_x_assum `run_from fuel ctx fn s = _` mp_tac >> simp[run_from_def]) >>
  `EVERY (\i. ~MEM i.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) bb.bb_instructions` by
    (drule_all EVERY_fn_lookup_block >> simp[]) >>
  qspecl_then [`LENGTH bb.bb_instructions - s.vs_inst_idx`, `bb`, `s`, `G`, `tn`]
    mp_tac decode_abort_block_outcomes_update >> simp[] >> strip_tac >>
  drule_all gas_path_decode_abort_origin >>
  disch_then (qspec_then `explicit` strip_assume_tac) >>
  qpat_assum `EVERY _ (fn_insts fn)`
    (mp_tac o MATCH_MP (Q.INST [`memory` |-> `T`, `explicit` |-> `explicit`,
      `ctx` |-> `ctx`, `os` |-> `os`] gas_origin_path_outcomes_update)) >>
  disch_then (qspecl_then [`s`, `[]`, `Abort Revert_abort post`] mp_tac) >>
  simp[map_result_state_def] >> strip_tac >>
  qpat_assum `gas_origin_path T explicit ctx fn (s with vs_outcomes := os) [] _`
    (mp_tac o MATCH_MP gas_origin_path_erase) >> simp[gas_marked_path_def] >> strip_tac >>
  `gas_path ctx fn (s with vs_outcomes := os) 0
    (Abort Revert_abort (post with vs_outcomes := os))` by metis_tac[gas_path_mem_exec] >>
  irule (cj 4 gas_origin_ptr_path_rules) >>
  simp[decode_stop_outcomes_update, allocas_from_def, allocas_below_fmp_def] >>
  qexists_tac `fuel` >>
  simp[run_from_def, ghost_run_def, map_result_state_def] >>
  qpat_x_assum `ghost_run F fuel ctx fn PG G tn s = _` mp_tac >> simp[ghost_run_def]
QED

Theorem gas_origin_ptr_path_outcomes_update:
  EVERY (\i. ~MEM i.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) (fn_insts fn) ==>
  !s G tn marks r G' tn'.
    gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (r,G',tn') ==>
    gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s with vs_outcomes := os,G,tn) marks
      (map_result_state (\t. t with vs_outcomes := os) r,G',tn')
Proof
  strip_tac >>
  qsuff_tac `!cx st marks out. gas_origin_ptr_path F cx st marks out ==>
    !s G tn r G' tn'.
      cx = (D,lo,explicit,ctx,fn,PG) /\ st = (s,G,tn) /\ out = (r,G',tn') ==>
      gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
        (s with vs_outcomes := os,G,tn) marks
        (map_result_state (\t. t with vs_outcomes := os) r,G',tn')`
  >- metis_tac[] >>
  ho_match_mp_tac gas_origin_ptr_path_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[]
  >- (simp[map_result_state_def] >> irule (cj 1 gas_origin_ptr_path_rules) >> simp[])
  >- (drule_all (SRULE [] gas_origin_ptr_edge_outcomes_update) >>
      simp[map_result_state_def] >> metis_tac[cj 2 gas_origin_ptr_path_rules])
  >- (drule_all (SRULE [] gas_origin_ptr_edge_outcomes_update) >> strip_tac >>
      metis_tac[cj 3 gas_origin_ptr_path_rules, exit_result_outcomes_update]) >>
  qpat_assum `Abort Revert_abort post = run_from _ _ _ _`
    (fn th => pure_rewrite_tac [GSYM th]) >> simp[map_result_state_def] >>
  irule (SRULE [] gas_origin_ptr_stop_outcomes_update) >> simp[] >> metis_tac[]
QED

Theorem gas_origin_ptr_focus_outcomes_update:
  EVERY (\i. ~MEM i.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; INVOKE]) (fn_insts fn) ==>
  !s G tn marks leaf leaf_pg leaf_g leaf_tn finish.
    gas_origin_ptr_focus F (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) marks (leaf,leaf_pg,leaf_g,leaf_tn,finish) ==>
    gas_origin_ptr_focus F (D,lo,explicit,ctx,fn,PG)
      (s with vs_outcomes := os,G,tn) marks
      (leaf,leaf_pg,leaf_g,leaf_tn,finish with vs_outcomes := os)
Proof
  strip_tac >>
  qsuff_tac `!cx st marks out. gas_origin_ptr_focus F cx st marks out ==>
    !s G tn leaf leaf_pg leaf_g leaf_tn finish.
      cx = (D,lo,explicit,ctx,fn,PG) /\ st = (s,G,tn) /\
      out = (leaf,leaf_pg,leaf_g,leaf_tn,finish) ==>
      gas_origin_ptr_focus F (D,lo,explicit,ctx,fn,PG)
        (s with vs_outcomes := os,G,tn) marks
        (leaf,leaf_pg,leaf_g,leaf_tn,finish with vs_outcomes := os)`
  >- metis_tac[] >>
  ho_match_mp_tac gas_origin_ptr_focus_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[]
  >- (drule_all (SRULE [] gas_origin_ptr_path_outcomes_update) >>
      simp[map_result_state_def] >> metis_tac[cj 1 gas_origin_ptr_focus_rules])
  >- (drule_all (SRULE [] gas_origin_ptr_path_outcomes_update) >>
      simp[map_result_state_def] >> metis_tac[cj 2 gas_origin_ptr_focus_rules]) >>
  imp_res_tac EVERY_fn_lookup_block >> imp_res_tac EVERY_get_instruction >>
  fs[]
QED
