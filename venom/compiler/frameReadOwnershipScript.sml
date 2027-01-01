Theory frameReadOwnership
Ancestors
  concretizeLayoutCutSafe o1SafeUpto decodeStopReach
  o1SafeUptoOf concretizePtrRow
  frameDemandOwnership frameJointDemand frameJointTrace frameOriginHistory
  frameOriginReachable frameJointTransition ptrDiscipline memLocDefs finite_map list pred_set

Theorem access_ok_read_site:
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\ lo <= byte /\
  byte IN range_bytes (source_memory_read_ranges inst s) ==>
  ?ops v b sz. mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
    FLOOKUP G v = SOME (b,sz) /\ b <= byte /\ byte < b + sz
Proof
  simp[access_ok_def, range_bytes_def] >> rpt strip_tac >>
  `len <> 0 /\ lo < off + len` by decide_tac >> gvs[] >>
  first_x_assum (qspecl_then [`off`,`len`] mp_tac) >> simp[] >>
  strip_tac >> qexistsl_tac [`ops`,`v`,`b`,`sz`] >> simp[]
QED

Theorem pure_decode_run_reads_nothing:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s ==>
  source_memory_read_ranges inst s = []
Proof
  strip_tac >>
  drule_all decodeStopReachTheory.decode_pure_window >>
  Cases_on `inst.inst_opcode` >>
  gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
      decodeAbortDefsTheory.operand_only_opcode_def,
      contextCodegenRelTheory.source_memory_read_ranges_def]
QED

Triviality reachable_read_discipline:
  frame_reachable F vs0 ctx stk PG G tn fn inst s /\
  ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut ctx vs0 /\ gas_cut ncut vs0 s /\
  byte IN range_bytes (source_memory_read_ranges inst s) ==>
  (decode_stop G tn fn s /\ decode_read_at fn inst s) \/ access_ok lo G fn inst s
Proof
  strip_tac >>
  `active_inst fn inst s` by
    (qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  `source_memory_read_ranges inst s <> []` by
    (strip_tac >> gvs[range_bytes_def]) >>
  Cases_on `decode_stop G tn fn s`
  >- (disj1_tac >> simp[] >>
      mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`, `fn` |-> `fn`,
                      `inst` |-> `inst`, `s` |-> `s`] decode_frame_window) >>
      impl_tac >- simp[] >>
      strip_tac >>
      `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by
        (fs[decodeAbortDefsTheory.pure_decode_opcode_def,
            decodeAbortDefsTheory.operand_only_opcode_def] >>
         gvs[contextCodegenRelTheory.source_memory_read_ranges_def]) >>
      gvs[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def,
          decodeAbortDefsTheory.decode_read_at_def] >>
      metis_tac[decodeStopReachTheory.active_inst_selected_block]) >>
  disj2_tac >>
  drule_then strip_assume_tac frame_reachable_until_decode
  >- (fs[ptr_discipline_upto_of_def, ptr_state_ok_def] >> metis_tac[]) >>
  drule_all_then assume_tac decodeStopReachTheory.active_inst_selected_block >>
  metis_tac[pure_decode_run_reads_nothing]
QED

Theorem joint_read_owner_birth_upto:
  joint_trace vs0 ctx q0 es qs q /\ vs0.vs_allocas = FEMPTY /\
  ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut ctx vs0 /\ gas_cut ncut vs0 (joint_state q) /\ (ctx_has_dalloca ctx ==> byte < w2n vs0.vs_initial_fmp) /\ j <= LENGTH es /\
  EL j (q0::qs) = JointConfig stk PG G tn current inst s oms om hs h /\
  byte IN joint_reads (EL j (q0::qs)) ==>
  byte < lo \/ in_revert_forward current s \/ (decode_stop G tn current s /\ decode_read_at current inst s) \/
  ?ops v b sz d owner aid t.
    mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
    FLOOKUP G v = SOME (b,sz) /\ b <= byte /\ byte < b + sz /\
    t < j /\ allocation_birth ctx (EL t (q0::qs)) (EL t es) d owner aid (b,sz) /\
    (!i. t < i /\ i <= j ==>
      d <= activation_depth (EL i (q0::qs)) /\
      activation_cache (EL i (q0::qs)) d owner aid (b,sz))
Proof
  strip_tac >> Cases_on `byte < lo` >> simp[] >>
  Cases_on `in_revert_forward current s` >> simp[] >>
  `LENGTH es = LENGTH qs` by metis_tac[joint_trace_def, joint_chain_length] >>
  `joint_config_reachable vs0 ctx (EL j (q0::qs))` by
    (drule joint_trace_prefix_reachable >> strip_tac >>
     Cases_on `j` >> gvs[EVERY_EL] >>
     rename1 `SUC k <= LENGTH qs` >> `k < LENGTH qs` by decide_tac >> metis_tac[]) >>
  `frame_reachable F vs0 ctx stk PG G tn current inst s` by
    (gvs[joint_config_reachable_def] >>
     drule joint_origin_history_erasure >> strip_tac >>
     metis_tac[origin_frame_erasure]) >>
  `gas_cut ncut vs0 s` by
    (drule_all trace_config_gas_cut >> gvs[joint_state_def]) >>
  `byte IN range_bytes (source_memory_read_ranges inst s)` by
    gvs[joint_reads_def] >>
  drule_all_then strip_assume_tac reachable_read_discipline
  >- simp[] >> disj2_tac >>
  `lo <= byte` by decide_tac >>
  drule_all access_ok_read_site >> strip_tac >>
  `(ctx_has_dalloca ctx ==> FST (b,sz) < w2n vs0.vs_initial_fmp)` by
    (simp[] >> strip_tac >> res_tac >> decide_tac) >>
  `(ctx_has_dalloca ctx ==>
     ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut ctx vs0 /\ gas_cut ncut vs0 s)` by simp[] >>
  drule_all joint_provenance_birth_upto >> strip_tac >>
  qexistsl_tac [`ops`,`v`,`b`,`sz`,`d`,`owner`,`aid`,`t`] >> simp[]
QED

Theorem joint_read_owner_birth:
  joint_trace vs0 ctx q0 es qs q /\ vs0.vs_allocas = FEMPTY /\
  ptr_discipline F lo ctx vs0 /\ (ctx_has_dalloca ctx ==> byte < w2n vs0.vs_initial_fmp) /\ j <= LENGTH es /\
  EL j (q0::qs) = JointConfig stk PG G tn current inst s oms om hs h /\
  byte IN joint_reads (EL j (q0::qs)) ==>
  byte < lo \/ in_revert_forward current s \/ (decode_stop G tn current s /\ decode_read_at current inst s) \/
  ?ops v b sz d owner aid t.
    mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
    FLOOKUP G v = SOME (b,sz) /\ b <= byte /\ byte < b + sz /\
    t < j /\ allocation_birth ctx (EL t (q0::qs)) (EL t es) d owner aid (b,sz) /\
    (!i. t < i /\ i <= j ==>
      d <= activation_depth (EL i (q0::qs)) /\
      activation_cache (EL i (q0::qs)) d owner aid (b,sz))
Proof
  strip_tac >>
  mp_tac (Q.INST [`ncut` |-> `SUC (LENGTH vs0.vs_gas_readings)`]
    joint_read_owner_birth_upto) >>
  simp[ptr_discipline_upto_whole] >>
  metis_tac[ptr_discipline_upto_whole, ptr_discipline_upto_implies_of,
    MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ptr_discipline_upto_of_mono)
      (Q.GENL [`P`,`fn`] fn_ptr_ok_concretize_ptr_ok)]
QED

Theorem joint_read_owner_birth_above_upto:
  joint_trace vs0 ctx q0 es qs q /\ vs0.vs_allocas = FEMPTY /\
  ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut ctx vs0 /\ gas_cut ncut vs0 (joint_state q) /\ (ctx_has_dalloca ctx ==> byte < w2n vs0.vs_initial_fmp) /\ j <= LENGTH es /\
  EL j (q0::qs) = JointConfig stk PG G tn current inst s oms om hs h /\
  byte IN joint_reads (EL j (q0::qs)) /\ lo <= byte /\
  ~in_revert_forward current s /\ ~(decode_stop G tn current s /\ decode_read_at current inst s) ==>
  ?ops v b sz d owner aid t.
    mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
    FLOOKUP G v = SOME (b,sz) /\ b <= byte /\ byte < b + sz /\
    t < j /\ allocation_birth ctx (EL t (q0::qs)) (EL t es) d owner aid (b,sz) /\
    (!i. t < i /\ i <= j ==>
      d <= activation_depth (EL i (q0::qs)) /\
      activation_cache (EL i (q0::qs)) d owner aid (b,sz))
Proof
  strip_tac >> drule_all joint_read_owner_birth_upto >> simp[]
QED

Theorem joint_read_owner_birth_above:
  joint_trace vs0 ctx q0 es qs q /\ vs0.vs_allocas = FEMPTY /\
  ptr_discipline F lo ctx vs0 /\ (ctx_has_dalloca ctx ==> byte < w2n vs0.vs_initial_fmp) /\ j <= LENGTH es /\
  EL j (q0::qs) = JointConfig stk PG G tn current inst s oms om hs h /\
  byte IN joint_reads (EL j (q0::qs)) /\ lo <= byte /\
  ~(decode_stop G tn current s /\ decode_read_at current inst s) /\
  ~in_revert_forward current s ==>
  ?ops v b sz d owner aid t.
    mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
    FLOOKUP G v = SOME (b,sz) /\ b <= byte /\ byte < b + sz /\
    t < j /\ allocation_birth ctx (EL t (q0::qs)) (EL t es) d owner aid (b,sz) /\
    (!i. t < i /\ i <= j ==>
      d <= activation_depth (EL i (q0::qs)) /\
      activation_cache (EL i (q0::qs)) d owner aid (b,sz))
Proof
  strip_tac >>
  mp_tac (Q.INST [`ncut` |-> `SUC (LENGTH vs0.vs_gas_readings)`]
    joint_read_owner_birth_above_upto) >>
  fs[ptr_discipline_upto_whole] >>
  metis_tac[ptr_discipline_upto_whole, ptr_discipline_upto_implies_of,
    MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ptr_discipline_upto_of_mono)
      (Q.GENL [`P`,`fn`] fn_ptr_ok_concretize_ptr_ok)]
QED
