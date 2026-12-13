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
  ptrDiscipline venomInst venomWf venomState finite_map list lowerDloadTargetHeadroom

(* These are quotation abbreviations only, not HOL definitions. Keeping the
   normal existential literally identical at entry and exit avoids drifting
   copies of the relational invariant. R is lexically within its witnesses. *)
val normal = ``\continuing R ds PH H un g j t.
  ?cs PG G tn f i s q emitted n pfuel t0 H0 un0 fs.
    frame_reachable vs C cs PG G tn f i s /\
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C cs PG G tn f i s /\
    (continuing ==> ~decode_stop G tn f s) /\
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
  disj1_tac >> pure_rewrite_tac [IMP_CLAUSES, AND_CLAUSES] >> irule th >> simp[] >>
  rpt (first_assum (irule_at Any)) >> simp[] >>
  qexists_tac `fuel` >> gvs[];

val dload_joint_covered_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  ALL_DISTINCT (fn_labels g) /\
  ((^normal) T (^covered) ds PH H un g j t \/
   dload_terminal_mode lo P vs C ds H un g j t) /\
  frame_reachable vs C' ds PH H un g j t /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ((^normal) F (\i n emitted. T) ds PH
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
  >- (pure_rewrite_tac [IMP_CLAUSES, AND_CLAUSES] >>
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
  rule_assum_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  asm_simp_tac bool_ss [IMP_CLAUSES, AND_CLAUSES]
QED

val dload_joint_covered_shift_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  ALL_DISTINCT (fn_labels g) /\
  ((^normal) T (\i n emitted. (^covered) i n emitted \/
      MEM i.inst_opcode [SHL; SHR; SAR]) ds PH H un g j t \/
   dload_terminal_mode lo P vs C ds H un g j t) /\
  frame_reachable vs C' ds PH H un g j t /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ((^normal) F (\i n emitted. T) ds PH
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
  >- (pure_rewrite_tac [IMP_CLAUSES, AND_CLAUSES] >> irule (SRULE [] dload_joint_covered_next_static) >> simp[] >>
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
  rule_assum_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  asm_simp_tac bool_ss [IMP_CLAUSES, AND_CLAUSES]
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

Theorem dload_joint_tracked_restore_next_static[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_initial_state_ok vs /\
  vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  ptr_discipline lo C vs /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  ALL_DISTINCT (fn_labels g) /\
  (^normal) T (\i n emitted. i.inst_opcode = SETFMP) ds PH H un g j t /\
  frame_reachable vs C' ds PH H un g j t /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^normal) F (\i n emitted. T) ds PH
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
  ((^normal) T (^final_covered)
      ds PH H un g j t \/
   dload_terminal_mode lo P vs C ds H un g j t) /\
  frame_reachable vs C' ds PH H un g j t /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ((^normal) F (\i n emitted. T) ds PH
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
  >- (pure_rewrite_tac [IMP_CLAUSES, AND_CLAUSES] >>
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
  rule_assum_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  asm_simp_tac bool_ss [IMP_CLAUSES, AND_CLAUSES]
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

Theorem dload_control_decode_supply:
  dload_control_match q f g s t i emitted n /\ ir_supply_covers_fn q f /\
  wf_function f /\ decode_stop G tn f s ==>
  ?bb bb' u v pre w.
    emitted = [i] /\ n = 0 /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb g.fn_blocks = SOME bb' /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    get_instruction bb' t.vs_inst_idx = SOME i /\
    lower_dload_insts_supply u bb.bb_instructions = (bb'.bb_instructions,v) /\
    lower_dload_insts_supply u (TAKE s.vs_inst_idx bb.bb_instructions) = (pre,w) /\
    t.vs_inst_idx = LENGTH pre /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
    (!k x. k < LENGTH bb.bb_instructions /\
      MEM (Var x) (EL k bb.bb_instructions).inst_operands ==>
      MEM x (fn_ir_vars f) /\ MEM x u.irs_used_vars)
Proof
  strip_tac >>
  `active_inst f i s` by fs[lowerDloadPtrRelTheory.dload_control_match_def] >>
  drule decodeStopReachTheory.decode_frame_window >>
  disch_then (qspecl_then [`tn`, `G`] mp_tac) >>
  impl_tac >- simp[] >> disch_then (assume_tac o CONJUNCT1) >>
  `i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES` by
    (gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def] >> metis_tac[]) >>
  `emitted = [i]` by
    (drule lowerDloadPtrRelTheory.dload_control_match_expansion >>
     simp[lowerDloadDefsTheory.lower_dload_inst_supply_def]) >>
  qpat_x_assum `dload_control_match _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [lowerDloadPtrRelTheory.dload_control_match_def]) >>
  `n = 0` by gvs[] >>
  drule_all lowerDloadConfiguredOriginsTheory.lower_dload_function_supply_block_at >>
  disch_then (qx_choosel_then [`prefix`, `u0`, `expanded`, `u1`, `post`] strip_assume_tac) >>
  `bi < LENGTH g.fn_blocks` by (simp[] >> decide_tac) >>
  `bs = u0` by simp[] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) f.fn_blocks) /\
   ALL_DISTINCT (MAP (\b. b.bb_label) g.fn_blocks)` by
    (drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >> fs[wf_function_def, fn_labels_def]) >>
  `lookup_block s.vs_current_bb f.fn_blocks = SOME (EL bi f.fn_blocks)` by
    (irule venomExecPropsTheory.MEM_lookup_block >> simp[MEM_EL] >> metis_tac[]) >>
  `lookup_block t.vs_current_bb g.fn_blocks = SOME (EL bi g.fn_blocks)` by
    (irule venomExecPropsTheory.MEM_lookup_block >>
     conj_tac >- metis_tac[EL_MEM] >>
     simp[] >> metis_tac[]) >>
  `get_instruction (EL bi f.fn_blocks) s.vs_inst_idx = SOME i /\
   get_instruction (EL bi g.fn_blocks) t.vs_inst_idx = SOME i` by
    (conj_tac
     >- (qpat_assum `active_inst f i s` mp_tac >>
         simp[contextCodegenRelTheory.active_inst_def, get_instruction_def] >> metis_tac[]) >>
     `active_inst g i t` by
       (qpat_assum `active_inst g (EL n emitted) t`
          (fn th =>
            qpat_assum `n = 0` (fn hn =>
              qpat_assum `emitted = [i]` (fn he =>
                ACCEPT_TAC (SIMP_RULE bool_ss [hn, he, EL, HD] th))))) >>
     `ALL_DISTINCT (fn_labels g)` by (PURE_REWRITE_TAC [fn_labels_def] >> first_assum ACCEPT_TAC) >>
     drule_all (Q.INST [`fn` |-> `g`, `inst` |-> `i`, `s` |-> `t`]
       (SPEC_ALL active_inst_block_lookup)) >>
     metis_tac[optionTheory.SOME_11]) >>
  `t.vs_inst_idx = LENGTH before` by simp[] >>
  `lower_dload_insts_supply u0 (TAKE s.vs_inst_idx (EL bi f.fn_blocks).bb_instructions) = (before,is) /\
   s.vs_inst_idx < LENGTH (EL bi f.fn_blocks).bb_instructions /\
   lower_dload_insts_supply u0 (EL bi f.fn_blocks).bb_instructions =
      ((EL bi g.fn_blocks).bb_instructions,u1)` by
    (conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >> simp[]) >>
  qexistsl_tac [`EL bi f.fn_blocks`, `EL bi g.fn_blocks`, `u0`, `u1`,
    `before`, `is`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >> rpt strip_tac >>
  `MEM (EL k (EL bi f.fn_blocks).bb_instructions) (fn_insts f)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >>
     qexists_tac `EL bi f.fn_blocks` >> simp[EL_MEM]) >>
  `MEM x (fn_ir_vars f)` by metis_tac[fn_ir_vars_operand] >>
  simp[] >>
  qpat_assum `lower_dload_blocks_supply q (TAKE bi f.fn_blocks) = (prefix,u0)`
    (mp_then Any irule lowerDloadConfiguredOriginsTheory.lower_dload_blocks_supply_used_vars_mono) >>
  fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
     venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >>
  metis_tac[]
QED

Triviality dload_decode_reloc_composes:
  dload_vars_match fl fs V G H tn un s t /\
  dload_live_layout lo s.vs_alloca_next t.vs_alloca_next fs /\
  t.vs_alloca_next <= fl /\ t.vs_alloca_next < 2 ** 254 /\
  (!v b z. FLOOKUP H v = SOME (b,z) ==>
    (rel v = b \/ rel v + z < dimword (:256)) /\
    (b + z < 2 ** 254 ==> rel v + z < 2 ** 254)) /\
  (!u v b z. FLOOKUP H u = SOME (b,z) /\ FLOOKUP H v = SOME (b,z) /\
    0 < z ==> rel u = rel v) ==>
  ?reloc.
    (!v b z. FLOOKUP G v = SOME (b,z) ==>
       (reloc v = b \/ reloc v + z < dimword (:256)) /\
       (b + z < 2 ** 254 ==> reloc v + z < 2 ** 254)) /\
    (!u v b z. FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\
       0 < z ==> reloc u = reloc v) /\
    (!v b z x. v IN V /\ FLOOKUP G v = SOME (b,z) /\ lookup_var v s = SOME x ==>
       reloc v = rel v)
Proof
  strip_tac >>
  `!v b z x. v IN V /\ lookup_var v s = SOME x /\ FLOOKUP G v = SOME (b,z) ==>
    ?c. FLOOKUP H v = SOME (c,z) /\
      (c = b \/ c + z < 2 ** 254) /\
      (0 < z ==> (c = b /\ fl <= b) \/ ?owner id. dload_live_site fs owner id b c z)` by
    (rpt strip_tac >>
     qpat_assum `dload_vars_match _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [lowerDloadPtrRelTheory.dload_vars_match_def]) >>
     disch_then (qspec_then `v` mp_tac) >> simp[] >> strip_tac >>
     Cases_on `lookup_var v t` >> gvs[] >>
     Cases_on `FLOOKUP H v`
     >- gvs[lowerDloadPtrRelTheory.dload_value_word_def] >>
     rename1 `FLOOKUP H v = SOME dst` >> PairCases_on `dst` >>
     fs[lowerDloadPtrRelTheory.dload_value_word_def]
     >- (drule lowerDloadPtrRelTheory.dload_pointer_word_resolves >>
         strip_tac >> gvs[] >>
         drule_all lowerDloadPtrRelTheory.dload_live_site_bounds >> strip_tac >>
         conj_tac >- decide_tac >> metis_tac[]) >>
     gvs[]) >>
  `!u v b z x y.
    u IN V /\ v IN V /\ lookup_var u s = SOME x /\ lookup_var v s = SOME y /\
    FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==> rel u = rel v` by
    (rpt strip_tac >>
     qpat_assum `!v b z x. _ ==> _` (qspecl_then [`u`, `b`, `z`, `x`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `c` (fn th =>
       assume_tac (CONJUNCT1 th) >> mp_tac (CONJUNCT2 (CONJUNCT2 th)))) >>
     qpat_assum `!v b z x. _ ==> _` (qspecl_then [`v`, `b`, `z`, `y`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `d` (fn th =>
       assume_tac (CONJUNCT1 th) >> mp_tac (CONJUNCT2 (CONJUNCT2 th)))) >>
     simp[] >> rpt strip_tac
     >- metis_tac[]
     >- (drule_all lowerDloadPtrRelTheory.dload_live_site_below_floor >>
         strip_tac >> decide_tac)
     >- (drule_all lowerDloadPtrRelTheory.dload_live_site_below_floor >>
         strip_tac >> decide_tac) >>
     `c = d` by metis_tac[lowerDloadPtrRelTheory.dload_live_site_positive_identity,
                          lowerDloadPtrRelTheory.dload_live_site_target_unique] >>
     metis_tac[]) >>
  qabbrev_tac `eligible = \v b z u.
    u IN V /\ IS_SOME (lookup_var u s) /\ FLOOKUP G u = SOME (b,z) /\
    (z = 0 ==> u = v)` >>
  qexists_tac `\v. case FLOOKUP G v of NONE => 0 | SOME (b,z) =>
    if ?u. eligible v b z u then rel (@u. eligible v b z u) else b` >>
  simp[] >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >> Cases_on `?u. eligible v b z u`
      >- (simp[] >>
          qabbrev_tac `u = @u. eligible v b z u` >>
          `eligible v b z u` by (unabbrev_all_tac >> metis_tac[SELECT_AX]) >>
          `u IN V /\ FLOOKUP G u = SOME (b,z)` by fs[Abbr `eligible`] >>
          `?x. lookup_var u s = SOME x` by fs[Abbr `eligible`, optionTheory.IS_SOME_EXISTS] >>
          rename1 `lookup_var u s = SOME x1` >>
          qpat_assum `!v b z x. _ ==> _` (qspecl_then [`u`, `b`, `z`, `x1`] mp_tac) >>
          impl_tac >- metis_tac[] >>
          disch_then (qx_choose_then `dstbase` (fn th =>
            assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT1 (CONJUNCT2 th)))) >>
          qpat_assum `!v b z. FLOOKUP H v = SOME (b,z) ==> _`
            (qspecl_then [`u`, `dstbase`, `z`] mp_tac) >>
          impl_tac >- first_assum ACCEPT_TAC >>
          disch_then assume_tac >> fs[wordsTheory.dimword_def] >> decide_tac) >>
      simp[]) >>
  conj_tac
  >- (rpt strip_tac >>
      `eligible u b z = eligible v b z` by
        (simp[FUN_EQ_THM, Abbr `eligible`] >> metis_tac[]) >>
      simp[]) >>
  rpt strip_tac >>
  `eligible v b z v` by simp[Abbr `eligible`] >>
  qabbrev_tac `u = @u. eligible v b z u` >>
  `eligible v b z u` by (unabbrev_all_tac >> metis_tac[SELECT_AX]) >>
  reverse COND_CASES_TAC >- metis_tac[] >>
  simp[] >> gvs[Abbr `eligible`, optionTheory.IS_SOME_EXISTS] >>
  Cases_on `z = 0` >> gvs[] >>
  qpat_assum `!u v b z x y. _ ==> _`
    (qspecl_then [`u`, `v`, `b`, `z`, `x'`, `x`] mp_tac) >>
  simp[]
QED

Triviality dload_decode_probe:
  dload_vars_match fl fs (set (fn_ir_vars f) DIFF {v | retpc_var f v}) G H tn un s t /\
  (!v b z x. MEM v (fn_ir_vars f) /\ ~retpc_var f v /\
    FLOOKUP G v = SOME (b,z) /\ lookup_var v s = SOME x ==> reloc v = rel v) /\
  FDOM G SUBSET set (fn_ir_vars f) /\ retpc_var f = retpc_var g /\
  dload_equal_environment s t /\
  (!v. ~retpc_var g v /\ op_taint un (Var v) = {} ==>
    lookup_var v u = OPTION_MAP (reloc_var_val H rel v) (lookup_var v t)) /\
  (!v. ~retpc_var g v /\ IS_SOME (lookup_var v t) ==> IS_SOME (lookup_var v u)) /\
  u.vs_labels = t.vs_labels /\ u.vs_call_ctx = t.vs_call_ctx /\
  u.vs_returndata = t.vs_returndata /\ u.vs_code = t.vs_code /\
  u.vs_data_section = t.vs_data_section ==>
  ?probe.
    execution_equiv (COMPL (set (fn_ir_vars f))) probe u /\
    (!v. ~retpc_var f v /\ op_taint tn (Var v) = {} ==>
      lookup_var v probe = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
    (!v. ~retpc_var f v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v probe)) /\
    probe.vs_labels = s.vs_labels /\ probe.vs_call_ctx = s.vs_call_ctx /\
    probe.vs_returndata = s.vs_returndata /\ probe.vs_code = s.vs_code /\
    probe.vs_data_section = s.vs_data_section
Proof
  strip_tac >>
  qabbrev_tac `probe = u with vs_vars :=
    FUNION (DRESTRICT u.vs_vars (set (fn_ir_vars f)))
           (DRESTRICT s.vs_vars (COMPL (set (fn_ir_vars f))))` >>
  `!v. lookup_var v probe =
       if MEM v (fn_ir_vars f) then lookup_var v u else lookup_var v s` by
    (simp[Abbr `probe`, lookup_var_def, FLOOKUP_FUNION, FLOOKUP_DRESTRICT] >>
     gen_tac >> Cases_on `MEM v (fn_ir_vars f)` >> simp[] >>
     Cases_on `FLOOKUP u.vs_vars v` >> simp[]) >>
  `execution_frame probe = execution_frame u` by simp[Abbr `probe`] >>
  qexists_tac `probe` >> conj_tac
  >- (asm_simp_tac bool_ss [stateEquivTheory.execution_equiv_def] >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >> Cases_on `MEM v (fn_ir_vars f)`
      >- (qpat_assum `dload_vars_match _ _ _ _ _ _ _ _ _`
            (mp_tac o REWRITE_RULE [lowerDloadPtrRelTheory.dload_vars_match_def]) >>
          disch_then (qspec_then `v` mp_tac) >> simp[] >> strip_tac >>
          `op_taint un (Var v) = {}` by fs[op_taint_def] >>
          qpat_assum `!v. ~retpc_var g v /\ op_taint un (Var v) = {} ==> _` (qspec_then `v` mp_tac) >>
          impl_tac >- metis_tac[] >> disch_tac >>
          Cases_on `lookup_var v s` >> Cases_on `lookup_var v t` >>
          gvs[] >>
          Cases_on `FLOOKUP G v` >> Cases_on `FLOOKUP H v` >>
          gvs[lowerDloadPtrRelTheory.dload_value_word_def, reloc_var_val_def,
              frameRelocationGuardedValuesTheory.word_agree_except_empty] >>
          rename1 `FLOOKUP G v = SOME src` >> PairCases_on `src` >>
          rename1 `FLOOKUP H v = SOME dst` >> PairCases_on `dst` >>
          fs[lowerDloadPtrRelTheory.dload_pointer_word_def, reloc_var_val_def, pairTheory.PAIR_EQ]
          >- (`reloc v = rel v` by metis_tac[] >>
              `x - n2w src0 + n2w dst0 + n2w (rel v) =
               (x - n2w src0 + n2w (rel v):bytes32) + n2w dst0` by
                simp[AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM] >>
              simp[wordsTheory.WORD_ADD_SUB, wordsTheory.WORD_ADD_SUB_SYM]) >>
          gvs[frameRelocationGuardedValuesTheory.word_agree_except_empty] >> metis_tac[]) >>
      `FLOOKUP G v = NONE` by
        (fs[pred_setTheory.SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
      Cases_on `lookup_var v s` >> asm_rewrite_tac[reloc_var_val_def, optionTheory.option_CLAUSES]) >>
  conj_tac
  >- (rpt strip_tac >> Cases_on `MEM v (fn_ir_vars f)` >> simp[] >>
      `IS_SOME (lookup_var v t)` by
        (fs[lowerDloadPtrRelTheory.dload_vars_match_def, optionTheory.IS_SOME_EQ_NOT_NONE] >>
         metis_tac[]) >>
      metis_tac[]) >>
  fs[Abbr `probe`, lowerDloadPtrCallTheory.dload_equal_environment_def,
     venom_state_component_equality]
QED

Triviality dload_decode_prefix_probe_index:
  decode_abort_prefix_at bb (u with vs_inst_idx := k) ==>
  if k < LENGTH bb.bb_instructions /\
     MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
  then
    ?m t' out.
      read_window_anchored bb.bb_instructions k m /\
      step_inst_base (EL k bb.bb_instructions) u = OK t' /\
      (EL k bb.bb_instructions).inst_outputs = [out] /\
      !v. pure_decode_run
            (TAKE (m - k) (DROP (SUC k) bb.bb_instructions))
            (update_var out v t' with vs_inst_idx := SUC u.vs_inst_idx)
  else pure_decode_run (DROP k bb.bb_instructions) u
Proof
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  IF_CASES_TAC >> simp[] >> strip_tac
  >- (`?t'. step_inst_base (EL k bb.bb_instructions) u = OK t' /\
       execution_equiv {} s' t'` by
        (irule readWindowTransportTheory.read_window_step_execution_equiv >> simp[] >>
         conj_tac >- metis_tac[] >>
         qexists_tac `u with vs_inst_idx := k` >>
         simp[stateEquivTheory.execution_equiv_def, lookup_var_def]) >>
      qexistsl_tac [`m`, `t'`, `out`] >> simp[] >>
      gen_tac >> irule readWindowTransportTheory.pure_decode_run_execution_equiv >>
      qexistsl_tac [`{}`, `update_var out v s' with vs_inst_idx := SUC k`] >>
      `execution_equiv {} (update_var out v s') (update_var out v t')` by
        metis_tac[stateEquivProofsTheory.update_var_execution_preserves] >>
      fs[stateEquivTheory.execution_equiv_def, lookup_var_def, EVERY_MEM]) >>
  irule readWindowTransportTheory.pure_decode_run_execution_equiv >>
  qexistsl_tac [`{}`, `u with vs_inst_idx := k`] >>
  simp[stateEquivTheory.execution_equiv_def, lookup_var_def, EVERY_MEM]
QED

Theorem dload_control_decode_stop:
  dload_control_match q f g s t i emitted n /\ ir_supply_covers_fn q f /\
  wf_function f /\ decode_stop G tn f s /\
  dload_boundary_core fl lo fs
    (set (fn_ir_vars f) DIFF {v | retpc_var f v}) Ws PG PH G H tn un s t cs ds /\
  FDOM G SUBSET set (fn_ir_vars f) /\ t.vs_alloca_next < 2 ** 254 ==>
  decode_stop H un g t
Proof
  strip_tac >>
  drule_all dload_control_decode_supply >>
  disch_then (qx_choosel_then [`bb`, `bb'`, `q0`, `q1`, `pre`, `qs`] strip_assume_tac) >>
  `retpc_var f = retpc_var g /\
   ALL_DISTINCT (MAP (\b. b.bb_label) g.fn_blocks)` by
    (fs[lowerDloadPtrRelTheory.dload_control_match_def] >>
     drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     fs[wf_function_def, fn_labels_def] >>
     metis_tac[o1ContractLowerDloadTheory.lower_dload_function_supply_retpc_var]) >>
  `(!b. MEM b g.fn_blocks /\ b.bb_label = t.vs_current_bb ==>
      lookup_block t.vs_current_bb g.fn_blocks = SOME b)` by
    metis_tac[venomExecPropsTheory.MEM_lookup_block] >>
  qpat_assum `dload_boundary_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [lowerDloadPtrAggregateTheory.dload_boundary_core_def]) >>
  `t.vs_alloca_next <= fl` by fs[lowerDloadPtrRelTheory.dload_memory_match_def] >>
  `!rel u.
    (!v b z. FLOOKUP H v = SOME (b,z) ==>
      (rel v = b \/ rel v + z < dimword (:256)) /\
      (b + z < 2 ** 254 ==> rel v + z < 2 ** 254)) /\
    (!u v b z. FLOOKUP H u = SOME (b,z) /\ FLOOKUP H v = SOME (b,z) /\
      0 < z ==> rel u = rel v) /\
    (!v. ~retpc_var g v /\ op_taint un (Var v) = {} ==>
      lookup_var v u = OPTION_MAP (reloc_var_val H rel v) (lookup_var v t)) /\
    (!v. ~retpc_var g v /\ IS_SOME (lookup_var v t) ==> IS_SOME (lookup_var v u)) /\
    u.vs_labels = t.vs_labels /\ u.vs_call_ctx = t.vs_call_ctx /\
    u.vs_returndata = t.vs_returndata /\ u.vs_code = t.vs_code /\
    u.vs_data_section = t.vs_data_section ==>
    decode_abort_prefix_at bb' (u with vs_inst_idx := t.vs_inst_idx)` by
    (rpt gen_tac >> strip_tac >>
     drule_all dload_decode_reloc_composes >>
     disch_then (qx_choose_then `reloc` strip_assume_tac) >>
     drule dload_decode_probe >> disch_then (qspecl_then [`u`, `reloc`, `rel`, `g`] mp_tac) >>
     impl_tac >- (asm_rewrite_tac[] >> simp[] >> metis_tac[]) >>
     disch_then (qx_choose_then `probe` strip_assume_tac) >>
     `decode_abort_prefix_at bb (probe with vs_inst_idx := s.vs_inst_idx)` by
       (qpat_assum `decode_stop G tn f s`
          (mp_tac o REWRITE_RULE [decode_stop_def, decode_prefix_reloc_ok_def]) >>
        strip_tac >>
        `bb'' = bb` by metis_tac[optionTheory.SOME_11] >>
        gvs[] >>
        qpat_assum `!reloc t. _ ==> _`
          (qspecl_then [`reloc`, `probe with vs_inst_idx := s.vs_inst_idx`] mp_tac) >>
        impl_tac >- fs[lookup_var_def] >>
        simp[decodeAbortDefsTheory.decode_abort_prefix_at_def]) >>
     irule lowerDloadSafetyLocationsTheory.ld_decode_abort_prefix_supply >>
     qexistsl_tac [`bb`, `f`, `i`, `pre`, `probe`, `s`, `q0`, `q1`, `qs`] >>
     simp[] >>
     fs[stateEquivTheory.execution_equiv_def, lookup_var_def] >> first_assum ACCEPT_TAC) >>
  `!v w. reloc_var_val H (\v. case FLOOKUP H v of SOME (b,z) => b | NONE => 0) v w = w` by
    (rpt gen_tac >> Cases_on `FLOOKUP H v` >> simp[reloc_var_val_def] >>
     rename1 `FLOOKUP H v = SOME span` >>
     PairCases_on `span` >> simp[wordsTheory.WORD_ADD_SUB]) >>
  `decode_abort_prefix_at bb' t` by
    (qpat_assum `!rel u. _ ==> decode_abort_prefix_at _ _`
       (qspecl_then [`\v. case FLOOKUP H v of SOME (b,z) => b | NONE => 0`, `t`] mp_tac) >>
     impl_tac
     >- (simp[] >> rpt strip_tac >> Cases_on `lookup_var v t` >> gvs[]) >>
     simp[combinTheory.K_THM]) >>
  simp[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def, decode_prefix_reloc_ok_def] >>
  rpt strip_tac >>
  qpat_assum `!rel u. _ ==> decode_abort_prefix_at _ _`
    (qspecl_then [`reloc`, `t'`] mp_tac) >>
  impl_tac >- fs[] >>
  disch_then (mp_tac o MATCH_MP dload_decode_prefix_probe_index) >> simp[]
QED

Triviality dload_joint_decode_headroom:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\
  (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  frame_reachable vs C' ds PH H un g j t ==>
  t.vs_alloca_next < 2 ** 254
Proof
  strip_tac >>
  `EVERY (\g. ALL_DISTINCT (fn_labels g)) C'.ctx_functions` by
    (drule_all lower_dload_stage_labels_distinct >> simp[]) >>
  `raw_reachable vs C' g j t` by
    metis_tac[frame_reachable_raw_certificate_labels] >>
  drule_all lowerDloadStageAmbientTheory.ld_stage_ambient_static >> strip_tac >>
  `mem_inv raw_mem_ok C vs` by fs[o1_src_inv_def] >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C` by metis_tac[lower_dload_stage_no_dalloca] >>
  RULE_ASSUM_TAC BETA_RULE >>
  drule_all (BETA_RULE lowerDloadRawCoverageTheory.ld_raw_coverage_fixed_static) >>
  disch_then DISJ_CASES_TAC
  >- (`t.vs_alloca_next < 2 ** 254 /\
       (ctx_has_dalloca C ==> t.vs_alloca_next <= w2n t.vs_initial_fmp)`
       suffices_by simp[] >>
      irule (BETA_RULE lowerDloadTargetHeadroomTheory.ld_owned_target_frontiers_static) >>
      goal_assum (drule_at Any) >>
      drule_all (BETA_RULE lowerDloadRawCoverageTheory.ld_raw_fixed_ambient_static) >> strip_tac >>
      qpat_x_assum `!fn. MEM fn C.ctx_functions ==> _` drule >>
      simp[] >> strip_tac >> simp[] >>
      qpat_x_assum `!fn. MEM fn C.ctx_functions ==> (_ /\ _) /\ _` drule >>
      simp[] >> strip_tac >> simp[] >>
      qexistsl_tac [`C'`, `P`, `Sigma`, `g`, `lo`, `names`, `j`, `vs`] >>
      asm_rewrite_tac[]) >>
  qpat_x_assum `_ \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
  fs[] >> metis_tac[]
QED

Theorem dload_boundary_transport_decode_stop:
  o1_ctx_shape C /\ frame_reachable vs C cs PG G tn f i s /\
  decode_stop G tn f s /\ ir_supply_covers_fn q f /\ FDOM G SUBSET fn_pv P f /\
  dload_boundary_core fl lo fs
    (set (fn_ir_vars f) DIFF {v | retpc_var f v}) Ws PG PH G H0 tn un0 s t0 cs ds /\
  dload_control_match q f g s t i emitted n /\
  dload_prefix_match pfuel C' PH emitted n t0 H0 un0 t H un /\
  t0.vs_alloca_next < 2 ** 254 ==>
  decode_stop H un g t
Proof
  strip_tac >>
  `wf_function f` by
    (drule_all frame_reachable_raw_certificate >> strip_tac >>
     metis_tac[o1_ctx_shape_function_wf]) >>
  drule_all dload_control_decode_supply >> strip_tac >>
  `FDOM G SUBSET set (fn_ir_vars f)` by
    metis_tac[fn_pv_ir_vars, pred_setTheory.SUBSET_TRANS] >>
  gvs[lowerDloadPtrPhaseTheory.dload_prefix_zero] >>
  irule dload_control_decode_stop >> simp[] >>
  goal_assum (drule_at (Pat `dload_boundary_core`)) >> metis_tac[]
QED

Theorem dload_joint_source_decode_stop:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\
  (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  frame_reachable vs C' ds PH H un g j t /\
  frame_reachable vs C cs PG G tn f i s /\ decode_stop G tn f s /\
  ir_supply_covers_fn q f /\ FDOM G SUBSET fn_pv P f /\
  dload_boundary_core fl lo fs
    (set (fn_ir_vars f) DIFF {v | retpc_var f v}) Ws PG PH G H0 tn un0 s t0 cs ds /\
  dload_control_match q f g s t i emitted n /\
  dload_prefix_match pfuel C' PH emitted n t0 H0 un0 t H un ==>
  decode_stop H un g t
Proof
  strip_tac >>
  `wf_function f` by
    (drule_all frame_reachable_raw_certificate >> strip_tac >>
     metis_tac[o1_ctx_shape_function_wf]) >>
  `t0.vs_alloca_next = t.vs_alloca_next` by
    (drule_all dload_control_decode_supply >> strip_tac >> gvs[lowerDloadPtrPhaseTheory.dload_prefix_zero]) >>
  `t0.vs_alloca_next < 2 ** 254` by metis_tac[dload_joint_decode_headroom] >>
  drule_all dload_boundary_transport_decode_stop >> simp[]
QED

val dload_joint_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  ALL_DISTINCT (fn_labels g) /\
  ((^normal) F (\i n emitted. T) ds PH H un g j t \/
   dload_terminal_mode lo P vs C ds H un g j t) /\
  frame_reachable vs C' ds PH H un g j t /\ ~decode_stop H un g t /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ((^normal) F (\i n emitted. T) ds PH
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
      `~decode_stop G tn f s` by
        (strip_tac >>
         `decode_stop H un g t` suffices_by simp[] >>
         irule dload_joint_source_decode_stop >>
         simp[] >> goal_assum (drule_at (Pat `dload_boundary_core`)) >>
         metis_tac[]) >>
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
  rule_assum_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  asm_simp_tac bool_ss [IMP_CLAUSES, AND_CLAUSES]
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
  (^normal) F (\i n emitted. T) [] [] FEMPTY entry_taint g j t``;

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
  pure_rewrite_tac [IMP_CLAUSES, AND_CLAUSES] >>
  conj_tac >- first_assum ACCEPT_TAC >>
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
  rule_assum_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  asm_simp_tac bool_ss [IMP_CLAUSES, AND_CLAUSES]
QED
