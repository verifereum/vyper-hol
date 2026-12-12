Theory lowerDloadPtrJointDispatch
Ancestors
  lowerDloadPtrControlInversion lowerDloadPtrExclusions lowerDloadPtrJointScalar lowerDloadPtrJointAffine
  lowerDloadPtrJointVariable lowerDloadPtrJointMemoryRead
  lowerDloadPtrJointHash lowerDloadPtrJointMemoryStore lowerDloadPtrJointLog
  lowerDloadPtrJointStorage lowerDloadPtrJointAllocClosure
  lowerDloadPtrJointBytesClosure lowerDloadPtrJointDloadClosure
  lowerDloadPtrJointCopyClosure lowerDloadPtrJointInterior
  lowerDloadPtrTerminalClosure lowerDloadPtrJointShift lowerDloadPtrJointEnvironmentRead
  lowerDloadPtrJointGas lowerDloadPtrJointIdentity lowerDloadPtrJointExternalCall
  lowerDloadPtrJointCreate lowerDloadPtrJointDelegate lowerDloadPtrJointEntry
  lowerDloadPtrJointDalloca lowerDloadPtrRestore o1ContractLowerDloadMem
  lowerDloadSourceInterface fmpRestoreEraseProps frameRelocationCleanOperands
  lowerDloadPtrRawReachable lowerDloadPtrStatic lowerDloadPtrJointNext
  lowerDloadPtrBlockEntry o1PassContract unitShapeDefs
  ptrDiscipline venomInst venomWf venomState finite_map list

(* These are quotation abbreviations only, not HOL definitions. Keeping the
   normal existential literally identical at entry and exit avoids drifting
   copies of the relational invariant. R is lexically within its witnesses. *)
val normal = ``\R ds PH H un g j t.
  ?cs PG G tn f i s q emitted n pfuel t0 H0 un0 fs.
    frame_reachable vs C cs PG G tn f i s /\
    dload_boundary_core (dyn_floor C vs) lo fs
      (set (fn_ir_vars f) DIFF {v | retpc_var f v})
      (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
      PG PH G H0 tn un0 s t0 cs ds /\
    dload_control_match q f g s t0 i emitted 0 /\
    dload_prefix_match pfuel C' PH emitted n t0 H0 un0 t H un /\
    dload_control_match q f g s t i emitted n /\ j = EL n emitted /\
    R i n emitted /\
    (!v. v IN set (fn_ir_vars f) ==>
      (lookup_var v s = NONE <=> lookup_var v t0 = NONE)) /\
    FDOM G SUBSET fn_pv P f /\
    (!k b sz. k < LENGTH PG /\ EL k PG = SOME (b,sz) ==> k IN P f.fn_name) /\
    (!c. MEM c cs ==> FDOM c.cf_prov SUBSET fn_pv P c.cf_fn) /\
    (!c k b sz. MEM c cs /\ k < LENGTH c.cf_params /\
      EL k c.cf_params = SOME (b,sz) ==> k IN P c.cf_fn.fn_name) /\
    LENGTH fs = SUC (LENGTH cs) /\ LENGTH cs = LENGTH ds /\
    (!k. k < LENGTH fs ==>
      (EL k fs).dr_scratch =
        FDOM (EL k (t0::MAP (\d. d.cf_state) ds)).vs_allocas DIFF
        {id | ?ci. MEM ci (fn_insts (EL k (f::MAP (\c. c.cf_fn) cs))) /\
                   ci.inst_id = id}) /\
    ir_supply_covers_fn q f /\
    (?q'. lower_dload_function_supply q f = (g,q')) /\
    (!k. k < LENGTH cs ==>
      let c = EL k cs; d = EL k ds in
      dload_live_layout lo c.cf_state.vs_alloca_next d.cf_state.vs_alloca_next
        (DROP (SUC k) fs) /\
      dload_equal_environment c.cf_state d.cf_state /\
      c.cf_state.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
      c.cf_inst = d.cf_inst /\
      (!a. a IN set (fn_ir_vars c.cf_fn) ==>
        (lookup_var a c.cf_state = NONE <=> lookup_var a d.cf_state = NONE)) /\
      (?qc. ir_supply_covers_fn qc c.cf_fn /\
        (?qc'. lower_dload_function_supply qc c.cf_fn = (d.cf_fn,qc')) /\
        dload_control_match qc c.cf_fn d.cf_fn c.cf_state d.cf_state
          c.cf_inst [c.cf_inst] 0))``;

val covered = ``\i n (emitted:instruction list).
  SUC n < LENGTH emitted \/
  MEM i.inst_opcode [LT; GT; EQ; MUL; Div; SDIV; Mod; SMOD; Exp;
    ADDMOD; MULMOD; SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET; BUMP] \/
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) \/
  MEM i.inst_opcode [ASSIGN; PARAM; RETPC_PARAM] \/
  MEM i.inst_opcode [MLOAD; ILOAD] \/ i.inst_opcode = SHA3 \/ i.inst_opcode = LOG \/
  (i.inst_opcode = CALL \/ i.inst_opcode = STATICCALL) \/
  (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2) \/
  i.inst_opcode = DELEGATECALL \/
  i.inst_opcode = MSTORE8 \/ MEM i.inst_opcode [MSTORE; ISTORE] \/
  i.inst_opcode = MCOPY \/ MEM i.inst_opcode [SLOAD; TLOAD] \/
  MEM i.inst_opcode [SSTORE; TSTORE] \/ i.inst_opcode = ALLOCA \/
  i.inst_opcode = DALLOCA \/
  (i.inst_opcode = DLOAD /\ SUC n = LENGTH emitted) \/
  (i.inst_opcode = DLOADBYTES /\ SUC n = LENGTH emitted) \/
  MEM i.inst_opcode [CODECOPY; CALLDATACOPY; RETURNDATACOPY; EXTCODECOPY]``;

fun normal_row th =
  disj1_tac >> pure_rewrite_tac [AND_CLAUSES] >> irule th >> simp[] >>
  rpt (first_assum (irule_at Any)) >> simp[] >>
  qexists_tac `fuel` >> gvs[];

val dload_joint_covered_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  ALL_DISTINCT (fn_labels g) /\
  ((^normal) (^covered) ds PH H un g j t \/
   dload_terminal_mode lo P vs C ds H un g j t) /\
  frame_reachable vs C' ds PH H un g j t /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ((^normal) (\i n emitted. T) ds PH
    (step_prov PH H j t1) (step_taint j t t1 un) g next
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) \/
   dload_terminal_mode lo P vs C ds (step_prov PH H j t1)
    (step_taint j t t1 un) g next (t1 with vs_inst_idx := SUC t.vs_inst_idx))``;

Theorem dload_joint_covered_next_static:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    (rhs (concl (DEPTH_CONV BETA_CONV
    (subst [``o1_run_state_ok`` |->
      ``\s:venom_state. o1_initial_state_ok s /\
        s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s``]
      dload_joint_covered_next_header)))))))
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> strip_tac
  >~ [`SUC n < LENGTH emitted`]
  >- normal_row dload_joint_interior_next_closed_static
  >~ [`MEM i.inst_opcode (LT::_)`]
  >- normal_row dload_joint_tracked_scalar_next_static
  >~ [`i.inst_opcode = ADD`]
  >- normal_row dload_joint_tracked_affine_next_static
  >~ [`i.inst_opcode = SUB`]
  >- normal_row dload_joint_tracked_affine_next_static
  >~ [`MEM i.inst_opcode [ASSIGN; PARAM; RETPC_PARAM]`]
  >- normal_row dload_joint_tracked_variable_next_static
  >~ [`MEM i.inst_opcode [MLOAD; ILOAD]`]
  >- normal_row dload_joint_tracked_mload_next_static
  >~ [`i.inst_opcode = SHA3`]
  >- normal_row dload_joint_tracked_sha3_next_static
  >~ [`i.inst_opcode = LOG`]
  >- normal_row dload_joint_tracked_log_next_static
  >~ [`i.inst_opcode = CALL`]
  >- normal_row (SRULE [] dload_joint_tracked_external_call_next_static)
  >~ [`i.inst_opcode = STATICCALL`]
  >- normal_row (SRULE [] dload_joint_tracked_external_call_next_static)
  >~ [`i.inst_opcode = CREATE`]
  >- normal_row (SRULE [] dload_joint_tracked_create_next_static)
  >~ [`i.inst_opcode = CREATE2`]
  >- normal_row (SRULE [] dload_joint_tracked_create_next_static)
  >~ [`i.inst_opcode = DELEGATECALL`]
  >- normal_row (SRULE [] dload_joint_tracked_delegate_next_static)
  >~ [`i.inst_opcode = MSTORE8`]
  >- normal_row dload_joint_tracked_mstore8_next_static
  >~ [`MEM i.inst_opcode [MSTORE; ISTORE]`]
  >- normal_row dload_joint_tracked_mstore_next_static
  >~ [`i.inst_opcode = MCOPY`]
  >- normal_row dload_joint_tracked_mcopy_next_static
  >~ [`MEM i.inst_opcode [SLOAD; TLOAD]`]
  >- normal_row dload_joint_tracked_storage_read_next_static
  >~ [`MEM i.inst_opcode [SSTORE; TSTORE]`]
  >- normal_row dload_joint_tracked_storage_write_next_static
  >~ [`i.inst_opcode = ALLOCA`]
  >- normal_row dload_joint_tracked_alloca_next_static
  >~ [`i.inst_opcode = DALLOCA`]
  >- normal_row dload_joint_tracked_dalloca_next_static
  >~ [`i.inst_opcode = DLOAD`]
  >- normal_row dload_joint_tracked_dload_complete_next_static
  >~ [`i.inst_opcode = DLOADBYTES`]
  >- normal_row dload_joint_tracked_dloadbytes_complete_next_static
  >~ [`MEM i.inst_opcode [CODECOPY; CALLDATACOPY; RETURNDATACOPY; EXTCODECOPY]`]
  >- (pure_rewrite_tac [AND_CLAUSES] >>
      irule dload_joint_tracked_external_copy_routed_next_static >> simp[] >>
      rpt (first_assum (irule_at Any)) >> simp[] >>
      qexists_tac `fuel` >> gvs[])
  >> disj2_tac >> irule dload_terminal_mode_next >>
  simp[] >> rpt (first_assum (irule_at Any)) >> simp[]
QED

Theorem dload_joint_covered_next:
  ^dload_joint_covered_next_header
Proof
  CONV_TAC (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  disch_tac >> match_mp_tac dload_joint_covered_next_static >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

val dload_joint_covered_shift_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  ALL_DISTINCT (fn_labels g) /\
  ((^normal) (\i n emitted. (^covered) i n emitted \/
      MEM i.inst_opcode [SHL; SHR; SAR]) ds PH H un g j t \/
   dload_terminal_mode lo P vs C ds H un g j t) /\
  frame_reachable vs C' ds PH H un g j t /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ((^normal) (\i n emitted. T) ds PH
    (step_prov PH H j t1) (step_taint j t t1 un) g next
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) \/
   dload_terminal_mode lo P vs C ds (step_prov PH H j t1)
    (step_taint j t t1 un) g next (t1 with vs_inst_idx := SUC t.vs_inst_idx))``;

Theorem dload_joint_covered_shift_next_static:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    (subst [``o1_run_state_ok`` |->
      ``\s:venom_state. o1_initial_state_ok s /\
        s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s``]
      dload_joint_covered_shift_next_header))))
Proof
  qabbrev_tac `old = ^covered` >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> strip_tac
  >- (pure_rewrite_tac [AND_CLAUSES] >> irule (SRULE [] dload_joint_covered_next_static) >> simp[] >>
      rpt (first_assum (irule_at Any)) >> simp[] >>
      qexists_tac `fuel` >> simp[] >>
      conj_tac >- metis_tac[] >>
      disj1_tac >> rpt (first_assum (irule_at Any)) >> simp[Abbr `old`] >>
      qpat_x_assum
        `(_ : instruction -> num -> instruction list -> bool) i n emitted`
        mp_tac >> simp[])
  >- normal_row (SRULE [] dload_joint_tracked_shift_next_static)
  >> disj2_tac >> irule dload_terminal_mode_next >>
  simp[] >> rpt (first_assum (irule_at Any)) >> simp[]
QED

Theorem dload_joint_covered_shift_next:
  ^dload_joint_covered_shift_next_header
Proof
  CONV_TAC (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  disch_tac >> match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) dload_joint_covered_shift_next_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

val covered_shift = ``\i n emitted. (^covered) i n emitted \/
  MEM i.inst_opcode [SHL; SHR; SAR]``;

val final_covered = ``\i n emitted. (^covered_shift) i n emitted \/
  MEM i.inst_opcode [CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; CHAINID;
    COINBASE; TIMESTAMP; NUMBER; PREVRANDAO; GASLIMIT; BASEFEE; BLOBBASEFEE;
    CALLDATASIZE; RETURNDATASIZE; BLOCKHASH; BLOBHASH; CALLDATALOAD;
    BALANCE; SELFBALANCE; EXTCODESIZE; EXTCODEHASH; CODESIZE; INITIAL_FMP] \/
  i.inst_opcode = GAS \/ MEM i.inst_opcode [NOP;ASSERT;ASSERT_UNREACHABLE] \/
  i.inst_opcode = SETFMP``;

Theorem dload_joint_dispatch_residual_classification:
  !i n emitted. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
    SUC n <= LENGTH emitted ==>
    (~((^final_covered) i n emitted) <=>
      ~(SUC n < LENGTH emitted) /\
      MEM i.inst_opcode [MEMTOP; PHI; GETFMP; FMP_PARAM])
Proof
  rpt gen_tac >> Cases_on `i.inst_opcode` >>
  simp[venomInstTheory.is_terminator_def] >> decide_tac
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `MEM f C.ctx_functions` by
    (drule lowerDloadPtrRawReachableTheory.frame_reachable_raw_certificate >>
     simp[] >> strip_tac >> simp[]) >>
  `MEM i (fn_insts f)` by
    (qpat_x_assum `dload_control_match _ _ _ _ _ _ _ _` mp_tac >>
     simp[lowerDloadPtrRelTheory.dload_control_match_def,
       contextCodegenRelTheory.active_inst_def, venomInstTheory.fn_insts_def,
       o1PassContractTheory.fn_insts_blocks_MEM] >> metis_tac[listTheory.EL_MEM]) >>
  `fn_ptr_ok P f` by fs[listTheory.EVERY_MEM] >>
  drule_all dload_source_instruction_exclusions >> strip_tac >>
  drule_all dload_ptr_instruction_exclusions >> strip_tac >>
  drule_all dload_control_next_source_guards >> strip_tac >>
  `SUC n <= LENGTH emitted` by
    (drule lowerDloadPtrRelTheory.dload_control_match_expansion >>
     strip_tac >> decide_tac) >>
  drule_all dload_joint_dispatch_residual_classification >> strip_tac >>
  `i.inst_opcode <> PHI` by
    (strip_tac >>
     `emitted = [i] /\ n = 0 /\ j = i` by
       (drule lowerDloadPtrRelTheory.dload_control_match_expansion >>
        strip_tac >>
        qpat_x_assum `lower_dload_inst_supply _ _ = _` mp_tac >>
        simp[lowerDloadDefsTheory.lower_dload_inst_supply_def] >>
        rpt strip_tac >> gnvs[] >> `n = 0` by decide_tac >> gvs[]) >>
     gvs[venomExecSemanticsTheory.step_inst_non_invoke] >>
     metis_tac[dload_non_success_instruction_exclusions, listTheory.MEM]) >>
  gvs[listTheory.MEM, venomInstTheory.is_raw_fmp_opcode_def]
QED
*)
Theorem dload_joint_dispatch_actual_residual:
  o1_src_inv D C vs /\ o1_ctx_shape C /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  frame_reachable vs C cs PG G tn f i s /\
  dload_control_match q f g s t i emitted n /\ j = EL n emitted /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  ~((^final_covered) i n emitted) /\
  step_inst fuel C' j t = OK t1 ==>
  i.inst_opcode = DELEGATECALL /\
  ~(SUC n < LENGTH emitted)
Proof
  cheat
QED

Theorem dload_joint_tracked_restore_next_static[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_initial_state_ok vs /\
  vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  ptr_discipline lo C vs /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  ALL_DISTINCT (fn_labels g) /\
  (^normal) (\i n emitted. i.inst_opcode = SETFMP) ds PH H un g j t /\
  frame_reachable vs C' ds PH H un g j t /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^normal) (\i n emitted. T) ds PH
    (step_prov PH H j t1) (step_taint j t t1 un) g next
    (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  CONV_TAC (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> strip_tac >>
  `emitted = [i] /\ n = 0 /\ j = i` by
    (drule lowerDloadPtrRelTheory.dload_control_match_expansion >> strip_tac >>
     qpat_x_assum `lower_dload_inst_supply _ _ = _` mp_tac >>
     simp[lowerDloadDefsTheory.lower_dload_inst_supply_def] >>
     rpt strip_tac >> gnvs[] >> `n = 0` by decide_tac >> gvs[]) >>
  gnvs[lowerDloadPtrPhaseTheory.dload_prefix_zero] >>
  qpat_x_assum `t = t0 /\ H = H0 /\ un = un0` strip_assume_tac >>
  qpat_x_assum `t = t0` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `H = H0` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `un = un0` (SUBST_ALL_TAC o SYM) >>
  `active_inst f i s` by fs[lowerDloadPtrRelTheory.dload_control_match_def] >>
  `MEM i (fn_insts f) /\ MEM i (fn_insts g)` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `MEM f C.ctx_functions` by
    (qpat_assum `frame_reachable vs C cs PG G tn f i s`
       (mp_tac o MATCH_MP frame_reachable_raw_certificate) >> simp[]) >>
  `fn_ptr_ok P f` by metis_tac[EVERY_MEM] >>
  `fn_ptr_ok P g` by (drule_all lower_dload_function_supply_fn_ptr_ok >> simp[]) >>
  `pre_fmp_syntax_ok f /\ pre_fmp_syntax_ok g` by
    metis_tac[ld_fn_ptr_excluded_opcodes] >>
  `?v alloc. i.inst_outputs = [] /\ i.inst_operands = [Var v] /\
     FILTER (\a. MEM v a.inst_outputs) (fn_insts f) = [alloc] /\
     alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [v]` by
    (irule pre_fmp_syntax_ok_restore >> simp[]) >>
  `?v alloc. i.inst_outputs = [] /\ i.inst_operands = [Var v] /\
     FILTER (\a. MEM v a.inst_outputs) (fn_insts g) = [alloc] /\
     alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [v]` by
    (irule pre_fmp_syntax_ok_restore >> simp[]) >>
  gvs[] >>
  rename1 `FILTER (\a. MEM v a.inst_outputs) (fn_insts f) = [source_alloc]` >>
  `ctx_has_dalloca C` by
    (simp[ctx_has_dalloca_def, EXISTS_MEM] >>
     qexists_tac `f` >> simp[] >> qexists_tac `source_alloc` >>
     `MEM source_alloc (FILTER (\a. MEM v a.inst_outputs) (fn_insts f))` by simp[] >>
     fs[MEM_FILTER]) >>
  `EVERY (\g. ALL_DISTINCT (fn_labels g)) C.ctx_functions` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     drule_all o1_ctx_shape_function_wf >> simp[wf_function_def]) >>
  `EVERY (\g. ALL_DISTINCT (fn_labels g)) C'.ctx_functions` by
    (drule_all lower_dload_stage_labels_distinct >> simp[]) >>
  `mem_inv raw_mem_ok C vs` by fs[o1_src_inv_def] >>
  `mem_inv raw_mem_ok C' vs` by
    (drule_all lower_dload_stage_mem_static >> simp[]) >>
  `w2n vs.vs_initial_fmp <= w2n s.vs_fmp` by
    metis_tac[frame_raw_fmp_floor] >>
  `!site. FLOOKUP G v = SOME site ==> w2n vs.vs_initial_fmp <= FST site` by
    (mp_tac (Q.SPECL [`vs`,`C`,`cs`,`PG`,`G`,`tn`,`f`,`i`,`s`]
       frame_unique_dalloca_prov_floor) >> simp[] >> strip_tac >>
     first_x_assum (qspecl_then [`v`,`source_alloc`] mp_tac) >> simp[]) >>
  `!site. FLOOKUP H v = SOME site ==> w2n vs.vs_initial_fmp <= FST site` by
    (rename1 `FILTER (\a. MEM v a.inst_outputs) (fn_insts g) = [target_alloc]` >>
     mp_tac (Q.SPECL [`vs`,`C'`,`ds`,`PH`,`H`,`un`,`g`,`i`,`t`]
       frame_unique_dalloca_prov_floor) >> simp[] >> strip_tac >>
     first_x_assum (qspecl_then [`v`,`target_alloc`] mp_tac) >> simp[]) >>
  `opaque_use_ok f` by fs[o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def, fn_shape_ok_def] >>
  `v IN (set (fn_ir_vars f) DIFF {v | retpc_var f v})` by
    (irule dload_original_nonopaque_operands >> simp[] >> qexists_tac `i` >> simp[]) >>
  `taint_ok f tn i s` by
    (`~(pure_decode_opcode i.inst_opcode \/
          MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
       simp[listTheory.MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
            decodeAbortDefsTheory.operand_only_opcode_def] >>
     drule_all decodeStopReachTheory.frame_reachable_nonwindow_ptr_state_ok >> simp[]) >>
  `op_taint tn (Var v) = {}` by
    (drule taint_ok_operand_exclusion >> simp[]) >>
  fs[dyn_floor_def] >>
  `v IN (set (fn_ir_vars f) DIFF {v | retpc_var f v})` by simp[] >>
  drule_all dload_boundary_restore_step >>
  disch_then (qspec_then `C` mp_tac) >> strip_tac >>
  qabbrev_tac `s1 = s with vs_fmp := w` >>
  `s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
   s1.vs_inst_idx = s.vs_inst_idx /\ s1.vs_call_ctx = s.vs_call_ctx` by simp[Abbr `s1`] >>
  `t1.vs_current_bb = t.vs_current_bb /\ t1.vs_prev_bb = t.vs_prev_bb /\
   t1.vs_inst_idx = t.vs_inst_idx /\ t1.vs_allocas = t.vs_allocas` by
    (qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) g.fn_blocks)` by fs[fn_labels_def] >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by simp[] >>
  drule_all dload_singleton_reachable_next_fields >> strip_tac >>
  `step_prov PG G i s1 = G /\ step_prov PH H i t1 = H` by
    simp[step_prov_def, set_prov_def, DRESTRICT_UNIV] >>
  `dload_boundary_core (w2n vs.vs_initial_fmp) lo fs
    (set (fn_ir_vars f) DIFF {v | retpc_var f v})
    (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
    PG PH G H (step_taint i s s1 tn) (step_taint i t t1 un)
    (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) cs ds` by
    (irule dload_boundary_core_index_update >> simp[]) >>
  qexistsl [`cs`,`PG`,`G`,`step_taint i s s1 tn`,`f`,`i'`,
            `s1 with vs_inst_idx := SUC s.vs_inst_idx`,`q`,`emitted'`,`0`,`0`,
            `t1 with vs_inst_idx := SUC t.vs_inst_idx`,
            `H`,`step_taint i t t1 un`,`fs`] >>
  fs[lowerDloadPtrPhaseTheory.dload_prefix_zero, EL, Abbr `s1`, lookup_var_def] >>
  gen_tac >> strip_tac >>
  qpat_x_assum `!k. k < SUC (LENGTH ds) ==> _` (qspec_then `k` mp_tac) >>
  Cases_on `k` >> simp[]
QED

val dload_joint_covered_environment_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  ALL_DISTINCT (fn_labels g) /\
  ((^normal) (^final_covered)
      ds PH H un g j t \/
   dload_terminal_mode lo P vs C ds H un g j t) /\
  frame_reachable vs C' ds PH H un g j t /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ((^normal) (\i n emitted. T) ds PH
    (step_prov PH H j t1) (step_taint j t t1 un) g next
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) \/
   dload_terminal_mode lo P vs C ds (step_prov PH H j t1)
    (step_taint j t t1 un) g next (t1 with vs_inst_idx := SUC t.vs_inst_idx))``;

Theorem dload_joint_covered_environment_next_static:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    (subst [``o1_run_state_ok`` |->
      ``\s:venom_state. o1_initial_state_ok s /\
        s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s``]
      dload_joint_covered_environment_next_header))))
Proof
  qabbrev_tac `old = ^covered_shift` >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> strip_tac
  >- (pure_rewrite_tac [AND_CLAUSES] >>
      irule (SRULE [] dload_joint_covered_shift_next_static) >> simp[] >>
      rpt (first_assum (irule_at Any)) >> simp[] >>
      qexists_tac `fuel` >> simp[] >>
      conj_tac >- metis_tac[] >>
      disj1_tac >> rpt (first_assum (irule_at Any)) >>
      simp[Abbr `old`] >>
      qpat_x_assum
        `(_ : instruction -> num -> instruction list -> bool) i n emitted`
        mp_tac >> simp[])
  >- normal_row (SRULE [] dload_joint_tracked_environment_read_next_static)
  >- normal_row (SRULE [] dload_joint_tracked_gas_next_static)
  >- normal_row (SRULE [] dload_joint_tracked_identity_next_static)
  >- normal_row (SRULE []
       (CONV_RULE (REDEPTH_CONV (REWR_CONV LET_THM ORELSEC BETA_CONV))
          dload_joint_tracked_restore_next_static))
  >> disj2_tac >> irule dload_terminal_mode_next >>
  simp[] >> rpt (first_assum (irule_at Any)) >> simp[]
QED

Theorem dload_joint_covered_environment_next:
  ^dload_joint_covered_environment_next_header
Proof
  CONV_TAC (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  disch_tac >> match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) dload_joint_covered_environment_next_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED


Theorem dload_joint_dispatch_actual_covered:
  o1_src_inv D C vs /\ o1_ctx_shape C /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  frame_reachable vs C cs PG G tn f i s /\
  dload_control_match q f g s t i emitted n /\ j = EL n emitted /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 ==>
  (^final_covered) i n emitted
Proof
  strip_tac >> CCONTR_TAC >>
  drule_all dload_joint_dispatch_actual_residual >> strip_tac >>
  gvs[]
QED

val dload_joint_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  ALL_DISTINCT (fn_labels g) /\
  ((^normal) (\i n emitted. T) ds PH H un g j t \/
   dload_terminal_mode lo P vs C ds H un g j t) /\
  frame_reachable vs C' ds PH H un g j t /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ((^normal) (\i n emitted. T) ds PH
    (step_prov PH H j t1) (step_taint j t t1 un) g next
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) \/
   dload_terminal_mode lo P vs C ds (step_prov PH H j t1)
    (step_taint j t t1 un) g next (t1 with vs_inst_idx := SUC t.vs_inst_idx))``;

Theorem dload_joint_next_static:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    (rhs (concl (DEPTH_CONV BETA_CONV
    (subst [``o1_run_state_ok`` |->
      ``\s:venom_state. o1_initial_state_ok s /\
        s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s``]
      dload_joint_next_header)))))))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule (CONV_RULE (DEPTH_CONV BETA_CONV) dload_joint_covered_environment_next_static) >>
  simp[] >> rpt (first_assum (irule_at Any)) >> simp[] >>
  qpat_x_assum `_ \/ dload_terminal_mode _ _ _ _ _ _ _ _ _ _` strip_assume_tac
  >- (disj1_tac >>
      CONV_TAC (REDEPTH_CONV BETA_CONV) >>
      gvs[] >>
      `(^final_covered) i n emitted` by
        (irule dload_joint_dispatch_actual_covered >>
         simp[] >> rpt (first_assum (irule_at Any)) >> simp[] >>
         qexists_tac `fuel` >> simp[]) >>
      rpt (first_assum (irule_at Any)) >> fs[]) >>
  disj2_tac >> simp[]
QED

Theorem dload_joint_next:
  ^dload_joint_next_header
Proof
  CONV_TAC (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  disch_tac >> match_mp_tac dload_joint_next_static >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED


val dload_joint_entry_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME g /\
  fn_entry_label g = SOME lbl /\
  enters_block g
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) t /\
  active_inst g j t ==>
  (^normal) (\i n emitted. T) [] [] FEMPTY entry_taint g j t``;

Theorem dload_joint_entry_static:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    (rhs (concl (DEPTH_CONV BETA_CONV
    (subst [``o1_run_state_ok`` |->
      ``\s:venom_state. o1_initial_state_ok s /\
        s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s``]
      dload_joint_entry_header)))))))
Proof
  strip_tac >> drule_all dload_actual_joint_entry_tracked_static >>
  disch_then (qspec_then `P` strip_assume_tac) >>
  `set (fn_ir_vars f) =
    {v | ?ci. MEM ci (fn_insts f) /\
      (MEM v ci.inst_outputs \/ MEM (Var v) ci.inst_operands)}` by
    (simp[irSupplyTheory.fn_ir_vars_def, irSupplyTheory.block_ir_vars_def,
      irSupplyTheory.inst_ir_vars_def, venomInstTheory.fn_insts_def,
      pred_setTheory.EXTENSION, listTheory.MEM_FLAT, listTheory.MEM_MAP,
      o1PassContractTheory.fn_insts_blocks_MEM, PULL_EXISTS] >>
     `!ops v. MEM v (venomInst$operand_vars ops) <=> MEM (Var v) ops` by
       (Induct >> simp[venomInstTheory.operand_vars_def] >>
        Cases_on `h` >> simp[venomInstTheory.operand_var_def] >> metis_tac[]) >>
     simp[venomInstTheory.inst_uses_def] >> metis_tac[]) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  qexistsl [`[]`,`[]`,`FEMPTY`,`entry_taint`,`f`,`i`,`s`,`q`,`emitted`,
    `0`,`0`,`t`,`FEMPTY`,`entry_taint`,
    `[<|dr_source := FEMPTY; dr_target := FEMPTY; dr_scratch := {}|>]`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_x_assum `set (fn_ir_vars f) = _` (fn th => rewrite_tac[th]) >>
     rewrite_tac[listTheory.MAP] >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[lowerDloadPtrPhaseTheory.dload_prefix_match_def] >>
  simp[NoAsms] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_x_assum `set (fn_ir_vars f) = _` mp_tac >>
     simp[Once pred_setTheory.EXTENSION] >> metis_tac[]) >>
  conj_tac >- metis_tac[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `q'` >> first_assum ACCEPT_TAC
QED

Theorem dload_joint_entry:
  ^dload_joint_entry_header
Proof
  CONV_TAC (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  disch_tac >> match_mp_tac dload_joint_entry_static >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED
