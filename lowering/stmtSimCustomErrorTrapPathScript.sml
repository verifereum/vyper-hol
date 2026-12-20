Theory stmtSimCustomErrorTrapPath
Ancestors
  stmtSimCustomErrorTrap fragExec fragGasPathMem gasCount venomExecSemantics
  venomInst venomState list readWindowTransport

Theorem ce_trap_eval_phis:
  !is s. eval_phis s (MAP ce_trap_inst is) = eval_phis s is
Proof
  Induct >> simp[eval_phis_def] >> rpt gen_tac >>
  Cases_on `h.inst_opcode = PHI` >>
  simp[ce_trap_inst_fields, eval_phis_def] >>
  `ce_trap_inst h = h` by simp[ce_trap_inst_def] >> simp[]
QED

Triviality ce_trap_decode_opcode:
  (pure_decode_opcode (ce_trap_inst i).inst_opcode \/
   MEM (ce_trap_inst i).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
  ce_trap_inst i = i
Proof
  Cases_on `i.inst_opcode = GAS \/ i.inst_opcode = INVOKE` >>
  simp[ce_trap_inst_def, decodeAbortDefsTheory.pure_decode_opcode_def,
       decodeAbortDefsTheory.operand_only_opcode_def]
QED

Triviality ce_trap_writes_between:
  writes_between (MAP ce_trap_inst xs) v lo hi <=> writes_between xs v lo hi
Proof
  simp[decodeAbortDefsTheory.writes_between_def, EL_MAP] >>
  `!i. MEM v (ce_trap_inst i).inst_outputs <=> MEM v i.inst_outputs` by
    (gen_tac >> rw[ce_trap_inst_def]) >>
  eq_tac >> strip_tac >> qexists_tac `i` >>
  `EL i (MAP ce_trap_inst xs) = ce_trap_inst (EL i xs)` by
    (irule listTheory.EL_MAP >> simp[]) >>
  metis_tac[]
QED

Triviality ce_trap_window_anchored:
  read_window_anchored (MAP ce_trap_inst xs) k m ==> read_window_anchored xs k m
Proof
  strip_tac >>
  mp_tac (Q.INST [`pos` |-> `\i:num. i`,
    `ys` |-> `xs`, `xs` |-> `MAP ce_trap_inst xs`,
    `ready` |-> `\i. i < LENGTH xs /\
      (pure_decode_opcode (ce_trap_inst (EL i xs)).inst_opcode \/
       MEM (ce_trap_inst (EL i xs)).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])`,
    `protected` |-> `FLAT (MAP inst_uses xs)`]
    readWindowTransportTheory.read_window_kept_positions) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (simp[ce_trap_writes_between] >> rpt conj_tac
      >- (gen_tac >> Cases_on `i < LENGTH xs` >> simp[listTheory.EL_MAP])
      >- (rpt strip_tac >>
          `EL i (MAP ce_trap_inst xs) = ce_trap_inst (EL i xs)` by
            (irule listTheory.EL_MAP >> simp[]) >>
          metis_tac[SIMP_RULE (srw_ss()) [] ce_trap_decode_opcode])
      >> rpt strip_tac >>
      `EL i (MAP ce_trap_inst xs) = ce_trap_inst (EL i xs)` by
        (irule listTheory.EL_MAP >> simp[]) >>
      fs[ce_trap_inst_fields] >>
      simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
      qexists_tac `EL i xs` >>
      simp[EL_MEM, venomWfPropsTheory.operand_var_in_inst_uses]) >>
  simp[]
QED

Triviality ce_trap_pure_decode_run:
  !xs s. pure_decode_run (MAP ce_trap_inst xs) s ==> pure_decode_run xs s
Proof

  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPEC `\is js s t. is = MAP ce_trap_inst js /\ t = s`
    (Q.GEN `R` decodeAbortDefsTheory.pure_decode_run_rel_transport)) >>
  BETA_TAC >> impl_tac
  >- (conj_tac >> rpt gen_tac >> strip_tac >> Cases_on `js` >> fs[] >>
      `ce_trap_inst h = h` by
        (irule ce_trap_decode_opcode >>
         fs[decodeAbortDefsTheory.decode_fault_at_def] >> metis_tac[]) >>
      metis_tac[]) >>
  metis_tac[]
QED

Triviality ce_trap_decode_abort_prefix:
  decode_abort_prefix_at (ce_trap_block bb) s ==> decode_abort_prefix_at bb s
Proof
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def, ce_trap_block_def] >>
  `!i. MEM (ce_trap_inst i).inst_opcode [MLOAD; ILOAD; SHA3] <=>
       MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` by
    (gen_tac >> rw[ce_trap_inst_def] >> gvs[]) >>
  Cases_on `~(s.vs_inst_idx < LENGTH bb.bb_instructions)` >> simp[]
  >- (simp[GSYM listTheory.MAP_DROP] >> MATCH_ACCEPT_TAC ce_trap_pure_decode_run) >>
  `EL s.vs_inst_idx (MAP ce_trap_inst bb.bb_instructions) =
    ce_trap_inst (EL s.vs_inst_idx bb.bb_instructions)` by
    (irule listTheory.EL_MAP >> simp[]) >>
  `MEM (ce_trap_inst (EL s.vs_inst_idx bb.bb_instructions)).inst_opcode [MLOAD; ILOAD; SHA3] <=>
   MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by simp[] >>
  simp[] >>
  Cases_on `MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (`ce_trap_inst (EL s.vs_inst_idx bb.bb_instructions) =
       EL s.vs_inst_idx bb.bb_instructions` by
        (qpat_assum `MEM (EL _ _).inst_opcode _` (strip_assume_tac o SRULE []) >>
         simp[ce_trap_inst_def]) >>
      fs[GSYM listTheory.MAP_DROP, GSYM listTheory.MAP_TAKE] >>
      strip_tac >> qexistsl_tac [`m`,`s'`,`out`] >> simp[] >>
      metis_tac[ce_trap_pure_decode_run, ce_trap_window_anchored]) >>
  fs[GSYM listTheory.MAP_DROP] >> MATCH_ACCEPT_TAC ce_trap_pure_decode_run
QED

Theorem ce_trap_edge_reflect:
  gas_path_mem_edge (ce_trap_ctx ctx) (ce_trap_fn fn) s n r /\
  (!e. r <> Error e) ==>
  n = 0 /\ gas_path_mem_edge ctx fn s 0 r
Proof
  simp[gas_path_mem_edge_def, ce_trap_fn_def, ce_trap_lookup_block] >>
  strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> gvs[] >>
  gvs[ce_trap_get_instruction] >>
  Cases_on `get_instruction x s.vs_inst_idx` >> gvs[] >>
  `x'.inst_opcode <> GAS /\ x'.inst_opcode <> INVOKE` by
    (Cases_on `x'.inst_opcode = GAS` >>
     Cases_on `x'.inst_opcode = INVOKE` >>
     gvs[ce_trap_error, exit_result_def]) >>
  gvs[ce_trap_inst_def, ce_trap_step_context, ce_trap_mem_safe_context,
      ce_trap_revert_forward_at, gas_count_step_def] >>
  qexists_tac `fuel` >>
  imp_res_tac ce_trap_decode_abort_prefix >>
  gvs[ce_trap_block_def, ce_trap_eval_phis, ce_trap_phi_prefix_length] >>
  metis_tac[]
QED

Theorem ce_trap_path_reflect_ind[local]:
  !c f s n r. gas_path_mem c f s n r ==>
    !ctx fn. c = ce_trap_ctx ctx /\ f = ce_trap_fn fn /\
      (!e. r <> Error e) ==>
      n = 0 /\ gas_path_mem ctx fn s 0 r
Proof
  ho_match_mp_tac gas_path_mem_ind >> rpt conj_tac >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >> gvs[]
  >- metis_tac[gas_path_mem_rules]
  >- (rename1 `gas_path_mem_edge _ _ s n (OK t)` >>
       `n = 0 /\ gas_path_mem_edge ctx fn s 0 (OK t)` by
         (irule ce_trap_edge_reflect >> simp[]) >>
       first_x_assum (qspecl_then [`ctx`, `fn`] mp_tac) >>
       simp[] >> strip_tac >>
       gvs[] >> metis_tac[gas_path_mem_rules, arithmeticTheory.ADD_0])
  >> metis_tac[ce_trap_edge_reflect, gas_path_mem_rules]
QED

Theorem custom_error_trap_path_reflect:
  gas_path_mem (ce_trap_ctx ctx) (ce_trap_fn fn) s n r /\
  (!e. r <> Error e) ==>
  n = 0 /\ gas_path_mem ctx fn s 0 r
Proof
  metis_tac[ce_trap_path_reflect_ind]
QED
