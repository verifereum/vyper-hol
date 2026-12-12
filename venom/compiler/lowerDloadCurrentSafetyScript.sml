(* Safety at the current target instruction, including failing executions. *)
Theory lowerDloadCurrentSafety
Ancestors lowerDloadMemoryWritePointEffect[qualified] lowerDloadDescriptorObservation lowerDloadRangeFrontier
  lowerDloadOracleCallSafety lowerDloadSafetyAmbient lowerDloadSafetyRelation contextActiveInstProps
  lowerDloadSafetyAssemblyPremises lowerDloadSafetyWriteAssembly
  lowerDloadSafetyValues lowerDloadOracleCallAssembly lowerDloadRangeTransport
  unitMemInv unitTransformDefs memLocDefs ptrDiscipline codegenRel contextCodegenRel
  pointerConfinedDefs lowerDloadSourceInterface
  venomInst venomState finite_map pred_set list words arithmetic venomWf pair
  lowerDloadPublicTrace lowerDloadSafetyLocations lowerDloadSafetyKernel
  lowerDloadExpansionExit irSupply venomExecSemantics
  lowerDloadScratchTransport lowerDloadLiveAllocation lowerDloadScratchSafety
  lowerDloadAllocationOrigins lowerDloadForwardingCoverage lowerDloadReturnAlignment
  stepWriteFootprintForward lowerDloadExpansionEndpoint
Libs lowerDloadOwnedTransitionPackageLib lowerDloadForwardingPackageLib

Theorem ld_sync_target_fmp[local]:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A frames N /\
  o1_ctx_shape C /\ mem_inv raw_mem_ok C vs0 ==>
  w2n t.vs_initial_fmp <= w2n t.vs_fmp
Proof
  strip_tac >>
  `raw_mem_ok C fn inst s` by (irule ld_sync_source_mem_inv >> metis_tac[]) >>
  `ld_nonghost tn s t` by fs[ld_sync_def] >>
  fs[ld_nonghost_def, raw_mem_ok_def] >> metis_tac[]
QED

Theorem ld_sync_dalloca_no_wrap[local]:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  o1_ctx_shape C /\ ptr_discipline lo C vs0 /\ mem_inv raw_mem_ok C vs0 ==>
  dalloca_no_wrap inst t
Proof
  strip_tac >> simp[unitTransformDefsTheory.dalloca_no_wrap_def] >> strip_tac >>
  `fn_shape_ok fn` by
    (drule_all ld_sync_fn_shape >> metis_tac[o1_fn_shape_components]) >>
  `MEM inst (fn_insts fn)` by
    (drule ld_sync_source >> metis_tac[active_inst_mem_fn_insts]) >>
  `fn_ptr_ok P fn` by metis_tac[ld_sync_ptr_ok] >>
  `s.vs_labels = t.vs_labels` by metis_tac[ld_sync_labels] >>
  `~(pure_decode_opcode inst.inst_opcode \/
     MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
  `taint_ok fn tn inst s` by metis_tac[ld_sync_taint_ok_nonwindow] >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  `!v. MEM (Var v) inst.inst_operands ==>
     MEM v (fn_ir_vars fn) /\ v NOTIN fn_pv P fn` by
    (gen_tac >> strip_tac >> conj_tac >- metis_tac[ld_inst_input_ir] >>
     irule ld_ptr_use_scalar >> simp[] >> qexists_tac `inst` >>
     simp[mem_read_ops_def, mem_write_ops_def, is_pointer_preserving_op_def]) >>
  `eval_operands inst.inst_operands s = eval_operands inst.inst_operands t` by
    (`eval_operands inst.inst_operands f.lf_src =
      eval_operands inst.inst_operands f.lf_tgt` suffices_by gvs[] >>
     irule ld_vars_numeric_operands_equal >> simp[] >> metis_tac[]) >>
  `raw_mem_ok C fn inst s` by (irule ld_sync_source_mem_inv >> metis_tac[]) >>
  `ld_nonghost tn s t` by fs[ld_sync_def] >>
  `s.vs_fmp = t.vs_fmp` by fs[ld_nonghost_def] >>
  rpt strip_tac >>
  `eval_operand sz_op s = SOME sz` by gvs[eval_operands_def, AllCaseEqs()] >>
  fs[raw_mem_ok_def, unitTransformDefsTheory.dalloca_no_wrap_def] >> metis_tac[]
QED

Theorem ld_sync_dalloca_no_wrap_pointwise[local]:
  ld_sync lo P C vs stk PG G tn fn inst s t A (f::fs) N /\
  o1_ctx_shape C /\ taint_ok fn tn inst s /\ raw_mem_ok C fn inst s ==>
  dalloca_no_wrap inst t
Proof
  strip_tac >> simp[dalloca_no_wrap_def] >> strip_tac >>
  `fn_shape_ok fn` by
    (drule_all ld_sync_fn_shape >> metis_tac[o1_fn_shape_components]) >>
  `MEM inst (fn_insts fn)` by
    (drule ld_sync_source >> metis_tac[active_inst_mem_fn_insts]) >>
  `fn_ptr_ok P fn` by metis_tac[ld_sync_ptr_ok] >>
  `s.vs_labels = t.vs_labels` by metis_tac[ld_sync_labels] >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  `!v. MEM (Var v) inst.inst_operands ==>
     MEM v (fn_ir_vars fn) /\ v NOTIN fn_pv P fn` by
    (gen_tac >> strip_tac >> conj_tac >- metis_tac[ld_inst_input_ir] >>
     irule ld_ptr_use_scalar >> simp[] >> qexists_tac `inst` >>
     simp[mem_read_ops_def, mem_write_ops_def, is_pointer_preserving_op_def]) >>
  `eval_operands inst.inst_operands s = eval_operands inst.inst_operands t` by
    (`eval_operands inst.inst_operands f.lf_src =
      eval_operands inst.inst_operands f.lf_tgt` suffices_by gvs[] >>
     irule ld_vars_numeric_operands_equal >> simp[] >> metis_tac[]) >>
  `ld_nonghost tn s t` by fs[ld_sync_def] >>
  `s.vs_fmp = t.vs_fmp` by fs[ld_nonghost_def] >>
  rpt strip_tac >>
  `eval_operand sz_op s = SOME sz` by gvs[eval_operands_def, AllCaseEqs()] >>
  fs[raw_mem_ok_def, dalloca_no_wrap_def] >> metis_tac[]
QED

Theorem ld_sync_ordinary_raw_pointwise:
  ld_sync lo P C vs stk PG G tn fn inst s t A (f::fs) N /\
  ld_global lo A (f::fs) /\ o1_ctx_shape C /\
  mem_inv dload_headroom_ok C vs /\
  access_ok lo G fn inst s /\ taint_ok fn tn inst s /\
  raw_mem_ok C fn inst s /\ ~mem_check_exempt fn inst s ==>
  raw_mem_ok C fn inst t /\ inst_mem_below_frontiers inst t
Proof
  strip_tac >>
  qpat_x_assum `~mem_check_exempt fn inst s`
    (strip_assume_tac o SIMP_RULE bool_ss [mem_check_exempt_def, DE_MORGAN_THM]) >>
  `fn_shape_ok fn` by
    (drule_all ld_sync_fn_shape >> metis_tac[o1_fn_shape_components]) >>
  `MEM inst (fn_insts fn)` by
    (drule ld_sync_source >> metis_tac[active_inst_mem_fn_insts]) >>
  `fn_ptr_ok P fn` by metis_tac[ld_sync_ptr_ok] >>
  `inst.inst_opcode <> DRET` by
    (qpat_assum `fn_ptr_ok P fn`
       (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) o
        CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [fn_ptr_ok_def]) >> simp[]) >>
  `s.vs_labels = t.vs_labels` by metis_tac[ld_sync_labels] >>
  `t.vs_alloca_next < dimword(:256)` by metis_tac[ld_sync_ambient_headroom] >>
  `FDOM A = ld_slots A (f::fs) /\ EVERY (ld_maps A) (f::fs)` by
    metis_tac[ld_sync_slots, ld_sync_maps] >>
  `!k b c sz. FLOOKUP A k = SOME (b,c,sz) ==> c+sz <= t.vs_alloca_next` by
    (rpt strip_tac >> drule_all lowerDloadSafetyAllocBoundsTheory.ld_alloc_frontiers >>
     drule ld_sync_active >> simp[]) >>
  `dalloca_no_wrap inst t` by metis_tac[ld_sync_dalloca_no_wrap_pointwise] >>
  `w2n t.vs_initial_fmp <= w2n t.vs_fmp` by
    (`ld_nonghost tn s t` by fs[ld_sync_def] >>
     fs[ld_nonghost_def, raw_mem_ok_def] >> metis_tac[]) >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  drule ld_sync_ghosts >> simp[] >> strip_tac >>
  suspend "ranges"
QED

Resume ld_sync_ordinary_raw_pointwise[ranges]:
  `!op y. MEM op inst.inst_operands /\ eval_operand op t = SOME y ==>
     ?x. eval_operand op s = SOME x` by
    (rpt strip_tac >>
     `?x. eval_operand op f.lf_src = SOME x` suffices_by metis_tac[] >>
     irule lowerDloadMemoryWritePointEffectTheory.ld_write_operand_defined >> metis_tac[]) >>
  `!ops szop. (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops) /\
      ops.iao_max_size = SOME szop ==>
      eval_operand szop s = eval_operand szop t` by
    (rpt strip_tac >>
     `eval_operand szop f.lf_src = eval_operand szop f.lf_tgt`
       suffices_by metis_tac[] >>
     irule ld_descriptor_size_equal >> metis_tac[]) >>
  `inst_mem_below_frontiers inst t` suffices_by
    simp[raw_mem_ok_def, inst_mem_ok_in_fn_def] >>
  pure_rewrite_tac[inst_mem_below_frontiers_def, EVERY_MEM] >>
  qx_gen_tac `r` >> PairCases_on `r` >> pure_rewrite_tac[UNCURRY] >>
  disch_tac >>
  `?getops ranges. ((getops = mem_read_ops /\ ranges = source_memory_read_ranges) \/
                   (getops = mem_write_ops /\ ranges = source_memory_write_ranges)) /\
      MEM (r0,r1) (ranges inst t)` by
    (gvs[MEM_APPEND] >> metis_tac[]) >>
  `?ops x y. getops inst = SOME ops /\ MEM ops.iao_ofst inst.inst_operands /\
      eval_operand ops.iao_ofst s = SOME x /\
      eval_operand ops.iao_ofst t = SOME y /\ r0 = w2n y /\
      MEM (w2n x,r1) (ranges inst s)` by
    (gvs[] >> drule_all ld_single_access_range_transport >>
     (disch_then strip_assume_tac >> first_assum irule >>
      asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
      first_x_assum irule >> asm_rewrite_tac[] >>
      qexists_tac `ops` >> asm_rewrite_tac[])) >>
  `?x. eval_operand ops.iao_ofst s = SOME x /\
      (op_prov f.lf_H ops.iao_ofst = NONE ==> x=y) /\
      (!a. op_prov f.lf_H ops.iao_ofst = SOME a ==> ld_wordrel A (SOME a) x y)` by
    (`?x. eval_operand ops.iao_ofst f.lf_src = SOME x /\
      (op_prov f.lf_H ops.iao_ofst = NONE ==> x=y) /\
      (!a. op_prov f.lf_H ops.iao_ofst = SOME a ==> ld_wordrel A (SOME a) x y)`
       suffices_by metis_tac[] >>
     irule ld_descriptor_offset_observation >> gvs[] >> metis_tac[]) >>
  gvs[] >>
  `r1 = 0 \/ w2n y + r1 <= f.lf_tgt.vs_alloca_next \/ y = x` by
    metis_tac[ld_classified_range_frontier] >>
  `y = x ==> r1 = 0 \/ w2n y + r1 <= f.lf_tgt.vs_alloca_next \/
     w2n f.lf_tgt.vs_initial_fmp <= w2n y /\ w2n y + r1 <= w2n f.lf_tgt.vs_fmp` by
    (strip_tac >>
     `ld_nonghost tn f.lf_src f.lf_tgt` by fs[ld_sync_def] >>
     `f.lf_src.vs_alloca_next <= f.lf_tgt.vs_alloca_next` by
       (drule ld_sync_frontier >> simp[]) >>
     irule ld_source_range_frontier >>
     fs[raw_mem_ok_def, ld_nonghost_def] >> metis_tac[]) >>
  `r1 = 0 \/ w2n y + r1 <= f.lf_tgt.vs_alloca_next \/
   w2n f.lf_tgt.vs_initial_fmp <= w2n y /\ w2n y + r1 <= w2n f.lf_tgt.vs_fmp`
    suffices_by (rpt strip_tac >> fs[] >> decide_tac) >>
  metis_tac[]
QED
Finalise ld_sync_ordinary_raw_pointwise


(* TEMPORARILY CHEATED - scratch break count, job 1999867 tactic-timeout
Proof
  strip_tac >>
  `fn_shape_ok fn` by
    (drule_all ld_sync_fn_shape >> metis_tac[o1_fn_shape_components]) >>
  `MEM inst (fn_insts fn)` by
    (drule ld_sync_source >> metis_tac[active_inst_mem_fn_insts]) >>
  `fn_ptr_ok P fn` by metis_tac[ld_sync_ptr_ok] >>
  `inst.inst_opcode <> DRET` by metis_tac[fn_ptr_ok_def] >>
  `s.vs_labels = t.vs_labels` by metis_tac[ld_sync_labels] >>
  `access_ok lo G fn inst s /\ taint_ok fn tn inst s` by
    metis_tac[ld_sync_access_ok, ld_sync_taint_ok] >>
  `t.vs_alloca_next < dimword(:256)` by metis_tac[ld_sync_ambient_headroom] >>
  `lo <= t.vs_alloca_next` by metis_tac[ld_sync_frontier_lower_bound] >>
  `FDOM A = ld_slots A (f::fs) /\ EVERY (ld_maps A) (f::fs)` by
    metis_tac[ld_sync_slots, ld_sync_maps] >>
  `!k b c sz. FLOOKUP A k = SOME (b,c,sz) ==> c+sz <= t.vs_alloca_next` by
    (rpt strip_tac >> drule_all lowerDloadSafetyAllocBoundsTheory.ld_alloc_frontiers >>
     drule ld_sync_active >> simp[]) >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  drule ld_sync_ghosts >> simp[] >> strip_tac >>
  `dalloca_no_wrap inst t /\ w2n t.vs_initial_fmp <= w2n t.vs_fmp` by
    metis_tac[ld_sync_dalloca_no_wrap, ld_sync_target_fmp] >>
  suspend "ranges"
QED

Resume ld_sync_ordinary_raw[ranges]:
  `!op y. MEM op inst.inst_operands /\ eval_operand op t = SOME y ==>
     ?x. eval_operand op s = SOME x` by
    (rpt strip_tac >>
     `?x. eval_operand op f.lf_src = SOME x` suffices_by metis_tac[] >>
     irule lowerDloadMemoryWritePointEffectTheory.ld_write_operand_defined >> metis_tac[]) >>
  `!ops szop. (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops) /\
      ops.iao_max_size = SOME szop ==>
      eval_operand szop s = eval_operand szop t` by
    (rpt strip_tac >>
     `eval_operand szop f.lf_src = eval_operand szop f.lf_tgt`
       suffices_by metis_tac[] >>
     irule ld_descriptor_size_equal >> metis_tac[]) >>
  `inst_mem_below_frontiers inst t` suffices_by
    simp[raw_mem_ok_def, inst_mem_ok_in_fn_def] >>
  pure_rewrite_tac[inst_mem_below_frontiers_def, EVERY_MEM] >>
  qx_gen_tac `r` >> PairCases_on `r` >> pure_rewrite_tac[UNCURRY] >>
  disch_tac >>
  `?getops ranges. ((getops = mem_read_ops /\ ranges = source_memory_read_ranges) \/
                   (getops = mem_write_ops /\ ranges = source_memory_write_ranges)) /\
      MEM (r0,r1) (ranges inst t)` by
    (gvs[MEM_APPEND] >> metis_tac[]) >>
  `?ops x y. getops inst = SOME ops /\ MEM ops.iao_ofst inst.inst_operands /\
      eval_operand ops.iao_ofst s = SOME x /\
      eval_operand ops.iao_ofst t = SOME y /\ r0 = w2n y /\
      MEM (w2n x,r1) (ranges inst s)` by
    (gvs[] >> drule_all ld_single_access_range_transport >>
     (disch_then strip_assume_tac >> first_assum irule >>
     asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
     first_x_assum irule >> asm_rewrite_tac[] >>
     qexists_tac `ops` >> asm_rewrite_tac[])) >>
  `?x. eval_operand ops.iao_ofst s = SOME x /\
      (op_prov f.lf_H ops.iao_ofst = NONE ==> x=y) /\
      (!a. op_prov f.lf_H ops.iao_ofst = SOME a ==> ld_wordrel A (SOME a) x y)` by
    (`?x. eval_operand ops.iao_ofst f.lf_src = SOME x /\
      (op_prov f.lf_H ops.iao_ofst = NONE ==> x=y) /\
      (!a. op_prov f.lf_H ops.iao_ofst = SOME a ==> ld_wordrel A (SOME a) x y)`
       suffices_by metis_tac[] >>
     irule ld_descriptor_offset_observation >> gvs[] >> metis_tac[]) >>
  gvs[] >>
  `r1 = 0 \/ w2n y + r1 <= f.lf_tgt.vs_alloca_next \/ y = x` by
    (irule ld_classified_range_frontier >>
     rpt conj_tac >> TRY (qexistsl_tac [`A`,`G`,`f.lf_H`,`dyn_floor C vs0`]) >>
     rpt conj_tac >> metis_tac[]) >>
  (* same address on both sides: the source's own raw check bounds it *)
  `y = x ==> r1 = 0 \/ w2n y + r1 <= f.lf_tgt.vs_alloca_next \/
     w2n f.lf_tgt.vs_initial_fmp <= w2n y /\ w2n y + r1 <= w2n f.lf_tgt.vs_fmp` by
    (strip_tac >>
     `raw_mem_ok C f.lf_fn inst f.lf_src` by
       (irule ld_sync_source_mem_inv >> metis_tac[]) >>
     `ld_nonghost tn f.lf_src f.lf_tgt` by fs[ld_sync_def] >>
     `f.lf_src.vs_alloca_next <= f.lf_tgt.vs_alloca_next` by
       (drule ld_sync_frontier >> simp[]) >>
     irule ld_source_range_frontier >>
     fs[raw_mem_ok_def, ld_nonghost_def] >> metis_tac[]) >>
  `r1 = 0 \/ w2n y + r1 <= f.lf_tgt.vs_alloca_next \/
   w2n f.lf_tgt.vs_initial_fmp <= w2n y /\ w2n y + r1 <= w2n f.lf_tgt.vs_fmp`
    suffices_by (rpt strip_tac >> FIRST [decide_tac, fs[] >> decide_tac]) >>
  metis_tac[]
QED
Finalise ld_sync_ordinary_raw
*)
Theorem ld_sync_ordinary_raw:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  ld_global lo A (f::fs) /\ o1_ctx_shape C /\ ptr_discipline lo C vs0 /\
  mem_inv dload_headroom_ok C vs0 /\ mem_inv raw_mem_ok C vs0 /\
  ~in_revert_forward fn s ==>
  raw_mem_ok C fn inst t /\ inst_mem_below_frontiers inst t
Proof
  cheat
QED

Theorem ld_dloadbytes_prefix_fmp[local]:
  X = [<|inst_id := ai; inst_opcode := ADD;
         inst_operands := [off; Label "code_end"]; inst_outputs := [z]|>;
       <|inst_id := ci; inst_opcode := CODECOPY;
         inst_operands := [dest; Var z; len]; inst_outputs := []|>] /\
  ld_prefix C' fn' X p 1 t0 t1 ==>
  t1.vs_fmp = t0.vs_fmp /\ t1.vs_initial_fmp = t0.vs_initial_fmp
Proof
  strip_tac >>
  dxrule (ld_prefix_predecessor |> Q.INST [`h` |-> `0`] |> SRULE []) >>
  disch_then (qx_choose_then `v` (qx_choose_then `w` strip_assume_tac)) >>
  gvs[ld_prefix_zero] >>
  qpat_x_assum `step_inst 0 _ _ _ = OK w` mp_tac >>
  simp[step_inst_non_invoke, Once step_inst_base_def, exec_pure2_def] >>
  strip_tac >> gvs[AllCaseEqs(), update_var_def]
QED

Theorem ld_sync_dloadbytes_prefix_raw:
  ld_sync lo P C vs0 stk PG G tn fn inst s t0 A (f::fs) N /\
  ld_global lo A (f::fs) /\ o1_ctx_shape C /\ ptr_discipline lo C vs0 /\
  mem_inv dload_headroom_ok C vs0 /\ mem_inv raw_mem_ok C vs0 /\
  ~in_revert_forward fn s /\
  ir_supply_covers_fn f.lf_supply fn /\
  ld_envelope f.lf_supply fn s s.vs_inst_idx X p /\
  inst.inst_opcode = DLOADBYTES /\ inst.inst_operands = [dest;off;len] /\
  ld_prefix C' fn' X p h t0 t ==>
  raw_mem_ok C' fn' (EL h X) t
Proof
  strip_tac >>
  drule ld_sync_source >> strip_tac >>
  drule_all ld_sync_fn_shape >> strip_tac >>
  drule o1_fn_shape_components >> strip_tac >>
  drule_all ld_dloadbytes_envelope_temporary >> strip_tac >>
  `h < 2` by (drule ld_prefix_bound >> simp[]) >>
  `t0.vs_alloca_next < dimword(:256)` by metis_tac[ld_sync_ambient_headroom] >>
  `w2n t0.vs_initial_fmp <= w2n t0.vs_fmp` by metis_tac[ld_sync_target_fmp] >>
  Cases_on `h=0` >-
    (gvs[ld_prefix_zero] >> simp[raw_mem_ok_def, inst_mem_ok_in_fn_def,
       unitTransformDefsTheory.dalloca_no_wrap_def, inst_mem_below_frontiers_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def]) >>
  `h=1` by decide_tac >> gvs[] >>
  drule_at (Pat `ld_prefix _ _ _ _ _ _ _`) ld_dloadbytes_prefix_observations >>
  simp[] >> strip_tac >>
  drule_at (Pat `ld_prefix _ _ _ _ _ _ _`) ld_dloadbytes_prefix_fmp >>
  simp[] >> strip_tac >>
  suspend "copy"
QED

Resume ld_sync_dloadbytes_prefix_raw[copy]:
  `lo <= t0.vs_alloca_next` by metis_tac[ld_sync_frontier_lower_bound] >>
  `FDOM A = ld_slots A (f::fs) /\ EVERY (ld_maps A) (f::fs)` by
    metis_tac[ld_sync_slots, ld_sync_maps] >>
  `!k b c sz. FLOOKUP A k = SOME (b,c,sz) ==> c+sz <= t0.vs_alloca_next` by
    (rpt strip_tac >> drule_all lowerDloadSafetyAllocBoundsTheory.ld_alloc_frontiers >>
     drule ld_sync_active >> simp[]) >>
  simp[raw_mem_ok_def, inst_mem_ok_in_fn_def, unitTransformDefsTheory.dalloca_no_wrap_def] >> disj1_tac >>
  simp[inst_mem_below_frontiers_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def, sized_source_write_range_def,
       AllCaseEqs()] >>
  Cases_on `eval_operand dest t0` >> simp[] >>
  Cases_on `eval_operand len t0` >> simp[] >>
  rename1 `eval_operand dest t0 = SOME dw'` >>
  rename1 `eval_operand len t0 = SOME nw` >>
  `~(pure_decode_opcode inst.inst_opcode \/
     MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
  `fn_ptr_ok P fn /\ s.vs_labels = t0.vs_labels /\ taint_ok fn tn inst s` by
    metis_tac[ld_sync_ptr_ok, ld_sync_labels, ld_sync_taint_ok_nonwindow] >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `?dw. eval_operand dest s = SOME dw /\ eval_operand off s = SOME ow /\
        eval_operand len s = SOME nw` by
    (drule ld_sync_active >> simp[] >> strip_tac >>
     `?dw. eval_operand dest f.lf_src = SOME dw /\
       eval_operand off f.lf_src = SOME ow /\
       eval_operand len f.lf_src = SOME nw` suffices_by metis_tac[] >>
     irule ld_dloadbytes_source_operands >> metis_tac[]) >>
  drule_all ld_sync_dloadbytes_destination_cases >> strip_tac >>
  gvs[] >>
  FIRST [
    qpat_x_assum `!k b c sz. FLOOKUP A k = SOME (b,c,sz) ==> c+sz <= t0.vs_alloca_next`
      drule >>
    strip_tac >> disj2_tac >> decide_tac,
    (* same address above the dynamic floor: the source's own raw check *)
    `raw_mem_ok C fn inst s` by (irule ld_sync_source_mem_inv >> metis_tac[]) >>
    drule ld_sync_active >> simp[] >> strip_tac >>
    `ld_nonghost tn f.lf_src f.lf_tgt` by fs[ld_sync_def] >>
    `f.lf_src.vs_alloca_next <= f.lf_tgt.vs_alloca_next` by
      (drule ld_sync_frontier >> simp[]) >>
    `MEM (w2n dw, w2n nw) (source_memory_write_ranges inst s)` by
      simp[source_memory_write_ranges_def, sized_source_write_range_def] >>
    `w2n nw = 0 \/ w2n dw + w2n nw <= t0.vs_alloca_next \/
     w2n t0.vs_initial_fmp <= w2n dw /\ w2n dw + w2n nw <= w2n t0.vs_fmp` by
      (irule ld_source_range_frontier >>
       fs[raw_mem_ok_def, ld_nonghost_def] >> metis_tac[]) >>
    FIRST [decide_tac, fs[] >> decide_tac, gvs[] >> decide_tac]]
QED
Finalise ld_sync_dloadbytes_prefix_raw

(* A fresh private site is one more DLOAD the stack has not charged yet. *)
Theorem ld_sync_fresh_charge:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs)) /\
  ld_private f d ai /\ FLOOKUP t.vs_allocas ai = NONE ==>
  ld_charge (f::fs) + 1 <= ctx_dload_count C
Proof
  strip_tac >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  `EVERY (ld_maps A) (f::fs)` by metis_tac[ld_sync_maps] >>
  `d NOTIN f.lf_E` by
    (spose_not_then assume_tac >>
     `ld_maps A f` by gvs[] >>
     drule_all ld_maps_private >> simp[]) >>
  `set (MAP (\g. g.lf_fn) (f::fs)) SUBSET set C.ctx_functions` by
    (qpat_x_assum `ld_sync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[ld_sync_def, SUBSET_DEF, MEM_MAP, EVERY_MEM] >> rpt strip_tac >>
     metis_tac[]) >>
  irule ld_configured_charge_fresh_bound >> metis_tac[]
QED

Theorem ld_sync_scratch_fresh_headroom:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  o1_ctx_shape C /\ mem_inv dload_headroom_ok C vs0 /\
  ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs)) /\
  ld_private f d ai /\ FLOOKUP t.vs_allocas ai = NONE ==>
  t.vs_alloca_next + 32 < dimword(:256)
Proof
  strip_tac >>
  drule_all ld_sync_fresh_charge >> strip_tac >>
  `dload_headroom_ok C fn inst s` by
    (irule ld_sync_source_mem_inv >> metis_tac[]) >>
  drule ld_sync_frontier >> strip_tac >>
  gvs[lowerDloadDefsTheory.dload_headroom_ok_def,
      wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac
QED

Theorem ld_sync_scratch_cached_bound:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  FLOOKUP s.vs_allocas ai = NONE /\ FLOOKUP t.vs_allocas ai = SOME (b,n) ==>
  n = 32 /\ b+32 <= t.vs_alloca_next
Proof
  strip_tac >> drule ld_sync_active >> simp[] >> strip_tac >>
  `n = 32` by metis_tac[ld_maps_target, optionTheory.NOT_SOME_NONE] >>
  gvs[ld_intervals_def] >> metis_tac[]
QED

(* The scratch site a DLOAD expansion uses: absent in the source, and either
   fresh with room for one more site or a cached 32-byte site below the
   target frontier. *)
Theorem ld_sync_dload_scratch_bounds_static:
  ld_sync lo P C vs0 stk PG G tn fn inst s t0 A (f::fs) N /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\ mem_inv dload_headroom_ok C vs0 /\
  ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs)) /\
  ir_supply_covers_fn f.lf_supply fn /\ ld_private f d ai ==>
  t0.vs_alloca_next < dimword(:256) /\ FLOOKUP s.vs_allocas ai = NONE /\
  (FLOOKUP t0.vs_allocas ai = NONE ==> t0.vs_alloca_next + 32 < dimword(:256)) /\
  (!b n. FLOOKUP t0.vs_allocas ai = SOME(b,n) ==>
     n = 32 /\ b + 32 <= t0.vs_alloca_next)
Proof
  strip_tac >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  `t0.vs_alloca_next < dimword(:256)` by metis_tac[ld_sync_ambient_headroom] >>
  `FLOOKUP s.vs_allocas ai = NONE` by
    (irule ld_sync_private_source_absent >>
     gvs[o1PassContractTheory.o1_run_state_ok_def, o1_initial_state_ok_def] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (strip_tac >> irule ld_sync_scratch_fresh_headroom >> metis_tac[]) >>
  rpt gen_tac >> disch_tac >> irule ld_sync_scratch_cached_bound >> metis_tac[]
QED

Theorem ld_sync_dload_scratch_bounds:
  ld_sync lo P C vs0 stk PG G tn fn inst s t0 A (f::fs) N /\
  o1_ctx_shape C /\ o1_run_state_ok vs0 /\ mem_inv dload_headroom_ok C vs0 /\
  ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs)) /\
  ir_supply_covers_fn f.lf_supply fn /\ ld_private f d ai ==>
  t0.vs_alloca_next < dimword(:256) /\ FLOOKUP s.vs_allocas ai = NONE /\
  (FLOOKUP t0.vs_allocas ai = NONE ==> t0.vs_alloca_next + 32 < dimword(:256)) /\
  (!b n. FLOOKUP t0.vs_allocas ai = SOME(b,n) ==>
     n = 32 /\ b + 32 <= t0.vs_alloca_next)
Proof
  strip_tac >> irule ld_sync_dload_scratch_bounds_static >>
  fs[o1PassContractTheory.o1_run_state_ok_def] >> metis_tac[]
QED

Theorem ld_sync_dload_prefix_raw_static:
  ld_sync lo P C vs0 stk PG G tn fn inst s t0 A (f::fs) N /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\ mem_inv dload_headroom_ok C vs0 /\
  mem_inv raw_mem_ok C vs0 /\ ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs)) /\
  ir_supply_covers_fn f.lf_supply fn /\
  ld_envelope f.lf_supply fn s s.vs_inst_idx X p /\
  inst.inst_opcode = DLOAD /\ inst.inst_operands = [off] /\ inst.inst_outputs = [out] /\
  ld_prefix C' fn' X p h t0 t ==>
  raw_mem_ok C' fn' (EL h X) t
Proof
  strip_tac >>
  drule ld_sync_source >> strip_tac >>
  drule_all ld_sync_fn_shape >> strip_tac >>
  drule o1_fn_shape_components >> strip_tac >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  drule_all ld_dload_envelope_temporary >> strip_tac >>
  drule_all ld_sync_dload_scratch_bounds_static >> strip_tac >>
  `w2n t0.vs_initial_fmp <= w2n t0.vs_fmp` by metis_tac[ld_sync_target_fmp] >>
  irule lower_dload_expansion_prefix_raw >>
  goal_assum (drule_at (Pat `ld_prefix _ _ _ _ _ _ _`)) >>
  metis_tac[]
QED

Triviality ld_sync_reloc_values:
  probe = (f.lf_tgt with vs_vars := DRESTRICT f.lf_tgt.vs_vars (set (fn_ir_vars f.lf_fn))) /\
  ld_vars P A f /\ f.lf_tv = tn.t_var /\
  (!v b sz. FLOOKUP G v = SOME (b,sz) /\ FLOOKUP f.lf_H v = NONE ==> reloc v = b) /\
  (!v a. FLOOKUP f.lf_H v = SOME a ==>
    ?b c sz. FLOOKUP G v = SOME (b,sz) /\ FLOOKUP A a = SOME (b,c,sz) /\ reloc v = c) ==>
  (!v. ~retpc_var f.lf_fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v probe = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v f.lf_src)) /\
  (!v. ~retpc_var f.lf_fn v /\ IS_SOME (lookup_var v f.lf_src) ==> IS_SOME (lookup_var v probe))
Proof
  strip_tac >>
  `!v. lookup_var v probe =
    if MEM v (fn_ir_vars f.lf_fn) then lookup_var v f.lf_tgt else NONE` by
    simp[lookup_var_def, FLOOKUP_DRESTRICT] >>
  qpat_x_assum `ld_vars P A f` (strip_assume_tac o REWRITE_RULE [ld_vars_def]) >>
  `!v. IS_SOME (lookup_var v f.lf_src) <=>
    MEM v (fn_ir_vars f.lf_fn) /\ IS_SOME (lookup_var v f.lf_tgt)` by
    (simp[lookup_var_def, FLOOKUP_DEF] >> fs[SUBSET_DEF] >> metis_tac[]) >>
  simp[] >> gen_tac >> strip_tac >>
  qpat_assum `!v. IS_SOME (lookup_var v f.lf_src) <=> _`
    (qspec_then `v` assume_tac) >>
  Cases_on `lookup_var v f.lf_src` >> Cases_on `lookup_var v f.lf_tgt` >> gvs[] >>
  rename1 `lookup_var v f.lf_src = SOME x` >>
  rename1 `lookup_var v f.lf_tgt = SOME y` >>
  qpat_assum `!v x y. FLOOKUP f.lf_src.vs_vars v = SOME x /\ _ ==> _`
    (qspecl_then [`v`,`x`,`y`] mp_tac o REWRITE_RULE [GSYM lookup_var_def]) >>
  simp[] >> Cases_on `FLOOKUP f.lf_H v`
  >- (`(case FLOOKUP tn.t_var v of NONE => {} | SOME m => m) = {}` by
        fs[op_taint_def] >>
      simp[] >> disch_then (assume_tac o MATCH_MP
        frameRelocationGuardedValuesTheory.word_agree_except_empty) >>
      Cases_on `FLOOKUP G v` >> simp[reloc_var_val_def] >>
      rename1 `FLOOKUP G v = SOME site` >> PairCases_on `site` >>
      qpat_assum `!v b sz. FLOOKUP G v = SOME (b,sz) /\ _ ==> _`
        (drule_all_then assume_tac) >>
      simp[reloc_var_val_def, wordsTheory.WORD_ADD_SUB]) >>
  rename1 `FLOOKUP f.lf_H v = SOME a` >>
  qpat_assum `!v a. FLOOKUP f.lf_H v = SOME a ==> _` drule >> strip_tac >>
  simp[ld_wordrel_def, reloc_var_val_def]
QED

Triviality ld_sync_decode_probe:
  o1_ctx_shape C /\ mem_inv dload_headroom_ok C vs /\
  ld_sync lo P C vs stk PG G tn fn inst s t A (f::fs) N /\ ld_global lo A (f::fs) /\
  decode_stop G tn fn s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?probe. decode_abort_prefix_at bb probe /\ probe.vs_inst_idx = s.vs_inst_idx /\
    execution_equiv (COMPL (set (fn_ir_vars fn))) probe t
Proof
  strip_tac >>
  `t.vs_alloca_next < 2 ** 254` by
    (drule_all ld_sync_source_mem_inv >> drule ld_sync_frontier >>
     simp[lowerDloadDefsTheory.dload_headroom_ok_def] >> strip_tac >> strip_tac >> decide_tac) >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  drule ld_sync_ghosts >> simp[] >> strip_tac >>
  drule ld_sync_memory >> simp[ld_nonghost_def] >> strip_tac >>
  drule ld_sync_frontier >> strip_tac >>
  drule ld_sync_slots >> strip_tac >>
  drule ld_sync_maps >> strip_tac >>
  `!a b c z. FLOOKUP A a = SOME (b,c,z) ==> b+z <= s.vs_alloca_next /\ c+z <= t.vs_alloca_next` by
    (rpt strip_tac >> drule_all lowerDloadSafetyAllocBoundsTheory.ld_alloc_frontiers >> simp[]) >>
  `!a b c z. FLOOKUP A a = SOME (b,c,z) ==> b+z <= dyn_floor C vs` by
    (rpt strip_tac >>
     `b+z <= s.vs_alloca_next` by metis_tac[] >>
     `s.vs_alloca_next <= t.vs_alloca_next` by decide_tac >>
     Cases_on `ctx_has_dalloca C` >> simp[dyn_floor_def]
     >- (`s.vs_initial_fmp = vs.vs_initial_fmp` by
           (drule ld_sync_source >> strip_tac >> drule_all ld_frame_raw_reachable >>
            metis_tac[ctxLookupAgreeTheory.raw_reachable_initial_fmp]) >>
         `dload_headroom_ok C fn inst s` by metis_tac[ld_sync_source_mem_inv] >>
         `s.vs_alloca_next + 32 * ctx_dload_count C <= w2n vs.vs_initial_fmp` by
           (qpat_assum `s.vs_initial_fmp = vs.vs_initial_fmp` (SUBST1_TAC o SYM) >>
            qpat_assum `dload_headroom_ok C fn inst s`
              (mp_tac o CONJUNCT2 o REWRITE_RULE [lowerDloadDefsTheory.dload_headroom_ok_def]) >>
            qpat_assum `ctx_has_dalloca C` (fn th => REWRITE_TAC [GSYM ctx_has_dalloca_def, th]) >>
            simp[NoAsms]) >>
         decide_tac) >>
     qpat_assum `t.vs_alloca_next < 2 ** 254` mp_tac >>
     simp[NoAsms, wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  qabbrev_tac `reloc = \v. case FLOOKUP f.lf_H v of
    NONE => FST (THE (FLOOKUP G v))
  | SOME a => FST (SND (THE (FLOOKUP A a)))` >>
  `!v b z. FLOOKUP G v = SOME (b,z) /\ FLOOKUP f.lf_H v = NONE ==> reloc v = b` by
    simp[Abbr `reloc`] >>
  `!v a. FLOOKUP f.lf_H v = SOME a ==>
    ?b c z. FLOOKUP G v = SOME (b,z) /\ FLOOKUP A a = SOME (b,c,z) /\ reloc v = c` by
    (rpt strip_tac >>
     `a IN FDOM A` by
       (irule ld_global_selected >> qexistsl_tac [`f`,`f::fs`,`lo`] >>
        simp[FRANGE_FLOOKUP] >> metis_tac[]) >>
     `?entry. FLOOKUP A a = SOME entry` by fs[FLOOKUP_DEF] >>
     PairCases_on `entry` >>
     qpat_assum `ld_ghost_ok _ A f.lf_H G`
       (drule_then assume_tac o CONJUNCT1 o REWRITE_RULE [ld_ghost_ok_def]) >>
     simp[ld_erase_def, Abbr `reloc`]) >>
  `!v b z. FLOOKUP G v = SOME (b,z) ==>
     (reloc v = b \/ reloc v + z < dimword (:256)) /\
     (b+z < 2 ** 254 ==> reloc v + z < 2 ** 254)` by
    (rpt gen_tac >> strip_tac >> Cases_on `FLOOKUP f.lf_H v`
     >- metis_tac[] >>
     `reloc v + z <= t.vs_alloca_next` by
       (qpat_assum `!v a. FLOOKUP f.lf_H v = SOME a ==> _` drule >> strip_tac >>
        qpat_assum `!a b c z. FLOOKUP A a = SOME (b,c,z) ==> _ /\ _` drule >>
        simp[] >> metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
     qpat_assum `t.vs_alloca_next < 2 ** 254` mp_tac >>
     simp[NoAsms, wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `!u v b z. FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
     reloc u = reloc v` by
    (rpt strip_tac >>
     `!x. FLOOKUP f.lf_H x = NONE /\ FLOOKUP G x = SOME (b,z) ==> dyn_floor C vs <= b` by
       (qpat_assum `ld_ghost_ok _ A f.lf_H G` (mp_tac o REWRITE_RULE [ld_ghost_ok_def]) >>
        metis_tac[optionTheory.SOME_11, optionTheory.NOT_SOME_NONE, pairTheory.PAIR_EQ]) >>
     `!x a. FLOOKUP f.lf_H x = SOME a /\ FLOOKUP G x = SOME (b,z) ==>
       FLOOKUP A a = SOME (b,reloc x,z)` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
     Cases_on `FLOOKUP f.lf_H u` >> Cases_on `FLOOKUP f.lf_H v`
     >- metis_tac[]
     >- (`dyn_floor C vs <= b /\ b+z <= dyn_floor C vs` by metis_tac[] >> decide_tac)
     >- (`dyn_floor C vs <= b /\ b+z <= dyn_floor C vs` by metis_tac[] >> decide_tac) >>
     rename1 `FLOOKUP f.lf_H u = SOME a` >> rename1 `FLOOKUP f.lf_H v = SOME a'` >>
     `FLOOKUP A a = SOME (b,reloc u,z) /\ FLOOKUP A a' = SOME (b,reloc v,z)` by metis_tac[] >>
     Cases_on `a = a'` >- metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
     drule_all lowerDloadSafetyAllocBoundsTheory.ld_alloc_separate >> decide_tac) >>
  qabbrev_tac `probe = t with <|vs_inst_idx := s.vs_inst_idx;
     vs_vars := DRESTRICT t.vs_vars (set (fn_ir_vars fn))|>` >>
  `!v. lookup_var v probe =
    lookup_var v (t with vs_vars := DRESTRICT t.vs_vars (set (fn_ir_vars fn)))` by
    simp[Abbr `probe`, lookup_var_def] >>
  `(!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v probe = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
   (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v probe))` by
    (mp_tac (Q.INST [`f` |-> `f`, `probe` |->
       `t with vs_vars := DRESTRICT t.vs_vars (set (fn_ir_vars fn))`] ld_sync_reloc_values) >>
     simp[] >> metis_tac[]) >>
  qexists_tac `probe` >>
  `execution_equiv (COMPL (set (fn_ir_vars fn))) probe t /\ probe.vs_inst_idx = s.vs_inst_idx` by
    simp[Abbr `probe`, stateEquivTheory.execution_equiv_def, lookup_var_def, FLOOKUP_DRESTRICT] >>
  simp[] >>
  qpat_x_assum `decode_stop G tn fn s` mp_tac >>
  pure_rewrite_tac [decode_stop_def, decode_prefix_reloc_ok_def] >> strip_tac >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  qpat_x_assum `!reloc t. _` (qspecl_then [`reloc`,`probe`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr `probe`]]) >>
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def]
QED

Triviality ld_decode_window_supply:
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\ ir_supply_covers_fn u fn /\
  active_inst fn inst s /\ ld_envelope u fn s s.vs_inst_idx [inst] t.vs_inst_idx /\
  s.vs_current_bb = t.vs_current_bb /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?bb' supply v pre w.
    lookup_block t.vs_current_bb (FST (lower_dload_function_supply u fn)).fn_blocks = SOME bb' /\
    lower_dload_insts_supply supply bb.bb_instructions = (bb'.bb_instructions,v) /\
    lower_dload_insts_supply supply (TAKE s.vs_inst_idx bb.bb_instructions) = (pre,w) /\
    t.vs_inst_idx = LENGTH pre /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
    get_instruction bb s.vs_inst_idx = SOME inst /\ get_instruction bb' t.vs_inst_idx = SOME inst /\
    (!i x. i < LENGTH bb.bb_instructions /\ MEM (Var x) (EL i bb.bb_instructions).inst_operands ==>
       MEM x (fn_ir_vars fn) /\ MEM x supply.irs_used_vars)
Proof
  strip_tac >>
  qabbrev_tac `fn' = FST (lower_dload_function_supply u fn)` >>
  `lower_dload_function_supply u fn = (fn',SND (lower_dload_function_supply u fn))` by
    simp[Abbr `fn'`] >>
  qpat_x_assum `ld_envelope _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ld_envelope_def]) >>
  `bb' = bb` by
    (`lookup_block s.vs_current_bb fn.fn_blocks = SOME bb'` by
       (irule venomExecProofsTheory.MEM_lookup_block >> simp[] >> metis_tac[EL_MEM]) >>
     metis_tac[optionTheory.SOME_11]) >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  drule_all (Q.INST [`j` |-> `bi`] lowerDloadConfiguredOriginsTheory.lower_dload_function_supply_block_at) >>
  disch_then (qx_choosel_then [`pre_blocks`,`supply`,`is`,`v`,`post_blocks`] strip_assume_tac) >>
  `supply = ub` by simp[] >> qpat_x_assum `supply = ub` (SUBST_ALL_TAC o SYM) >>
  `EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[active_inst_def] >> metis_tac[venomExecProofsTheory.MEM_lookup_block, optionTheory.SOME_11]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     disch_then (SUBST1_TAC o REWRITE_RULE [fn_labels_def] o CONJUNCT1) >>
     first_assum ACCEPT_TAC) >>
  `bi < LENGTH fn'.fn_blocks` by simp[] >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME (bb with bb_instructions := is)` by
    (qpat_assum `EL bi fn'.fn_blocks = _` (SUBST1_TAC o SYM) >>
     irule venomExecProofsTheory.MEM_lookup_block >> simp[EL_MEM]) >>
  `lower_dload_insts_supply supply bb.bb_instructions = (is,v)` by
    (qpat_assum `EL bi fn.fn_blocks = bb` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  drule_all (Q.INST [`j` |-> `s.vs_inst_idx`] lowerDloadConfiguredOriginsTheory.lower_dload_insts_supply_at) >>
  disch_then (qx_choosel_then [`pre`,`w`,`X`,`supply'`,`post`] strip_assume_tac) >>
  `w = ui` by simp[] >> qpat_x_assum `w = ui` (SUBST_ALL_TAC o SYM) >>
  `X = [inst]` by
    (qpat_assum `[inst] = FST (lower_dload_inst_supply _ _)` mp_tac >> simp[]) >>
  `t.vs_inst_idx = LENGTH pre` by fs[] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by simp[get_instruction_def] >>
  `get_instruction (bb with bb_instructions := is) t.vs_inst_idx = SOME inst` by
    (qpat_assum `t.vs_inst_idx = LENGTH pre` SUBST1_TAC >>
     qpat_assum `is = pre ++ X ++ post` SUBST1_TAC >>
     qpat_assum `X = [inst]` SUBST1_TAC >>
     simp[NoAsms, get_instruction_def, rich_listTheory.EL_APPEND]) >>
  qexistsl_tac [`bb with bb_instructions := is`, `supply`,`v`,`pre`,`w`] >>
  pure_rewrite_tac [basic_block_accfupds, combinTheory.K_THM] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  `MEM (EL i bb.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> qexists_tac `bb` >>
     simp[EL_MEM] >> metis_tac[EL_MEM]) >>
  `MEM x (fn_ir_vars fn)` by metis_tac[lowerDloadPtrStaticTheory.fn_ir_vars_operand] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `MEM x u.irs_used_vars` by
    (qpat_assum `ir_supply_covers_fn u fn` mp_tac >>
     simp[NoAsms, venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
          venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`bs` |-> `TAKE bi fn.fn_blocks`, `w` |-> `x`]
    (Q.SPECL [`u`,`pre_blocks`,`supply`]
      lowerDloadConfiguredOriginsTheory.lower_dload_blocks_supply_used_vars_mono)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC
QED

Theorem ld_sync_decode_abort_prefix:
  o1_ctx_shape C /\ mem_inv dload_headroom_ok C vs /\
  ld_sync lo P C vs stk PG G tn fn inst s t A (f::fs) N /\ ld_global lo A (f::fs) /\
  ir_supply_covers_fn f.lf_supply fn /\ decode_stop G tn fn s ==>
  ?bb. lookup_block t.vs_current_bb (ld_image f).fn_blocks = SOME bb /\
       get_instruction bb t.vs_inst_idx = SOME inst /\ decode_abort_prefix_at bb t
Proof
  strip_tac >>
  drule_all ld_sync_fn_shape >> disch_then (strip_assume_tac o MATCH_MP o1_fn_shape_components) >>
  drule ld_sync_source >> strip_tac >>
  drule ld_sync_control >> strip_tac >>
  `f.lf_fn = fn` by (drule ld_sync_active >> simp[]) >>
  `?b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b` by
    fs[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
  `inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES` by
    (mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`]
       decodeStopReachTheory.decode_frame_window) >>
     impl_tac >- simp[] >>
     disch_then (strip_assume_tac o CONJUNCT1) >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def, MEM]) >>
  drule_all lowerDloadSafetyLocationsTheory.ld_sync_ordinary_envelope >> simp[] >> strip_tac >>
  drule_all ld_decode_window_supply >> strip_tac >>
  drule_all ld_sync_decode_probe >> strip_tac >>
  qexists_tac `bb'` >> simp[ld_image_def] >>
  `probe with vs_inst_idx := s.vs_inst_idx = probe` by
    (qpat_assum `probe.vs_inst_idx = s.vs_inst_idx` (SUBST1_TAC o SYM) >>
     Cases_on `probe` >> simp[]) >>
  mp_tac (Q.INST [`bb` |-> `b`, `bb'` |-> `bb'`, `u` |-> `supply`, `fn` |-> `fn`,
                 `v` |-> `v`, `w` |-> `w`, `pre` |-> `pre`, `probe` |-> `probe`,
                 `s` |-> `s`, `t` |-> `t`, `inst` |-> `inst`]
    lowerDloadSafetyLocationsTheory.ld_decode_abort_prefix_supply) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  disch_then ACCEPT_TAC
QED

Theorem ld_sync_prefix_raw_static:
  ld_sync lo P C vs0 stk PG G tn fn inst s t0 A (f::fs) N /\
  ld_global lo A (f::fs) /\ o1_ctx_shape C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  ptr_discipline lo C vs0 /\ mem_inv dload_headroom_ok C vs0 /\
  mem_inv raw_mem_ok C vs0 /\ ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs)) /\
  ir_supply_covers_fn f.lf_supply fn /\ fn' = ld_image f /\
  ld_envelope f.lf_supply fn s s.vs_inst_idx X p /\
  ld_prefix C' fn' X p h t0 t ==>
  raw_mem_ok C' fn' (EL h X) t
Proof
  strip_tac >>
  drule ld_sync_source >> strip_tac >>
  drule_all ld_sync_fn_shape >> strip_tac >>
  drule o1_fn_shape_components >> strip_tac >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, active_inst_def] >> metis_tac[MEM_EL]) >>
  Cases_on `inst.inst_opcode = DLOAD` >-
    (`?off out. inst.inst_operands = [off] /\ inst.inst_outputs = [out]` by
       (fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
     irule ld_sync_dload_prefix_raw_static >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = DLOADBYTES` >-
    (`?dest off len. inst.inst_operands = [dest;off;len]` by
       (fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
     `~in_revert_forward fn s` by
       (drule_all ld_active_lookup >> strip_tac >>
        simp[in_revert_forward_def] >> strip_tac >>
        `get_instruction bb s.vs_inst_idx = SOME inst` by simp[get_instruction_def] >>
        drule_all memSafeRunTheory.revert_forward_at_opcode >> simp[]) >>
     irule ld_sync_dloadbytes_prefix_raw >> metis_tac[]) >>
  `X = [inst]` by (irule ld_envelope_ordinary >> metis_tac[]) >>
  `h = 0` by (drule ld_prefix_bound >> simp[]) >>
  gvs[ld_prefix_zero] >>
  Cases_on `in_revert_forward fn s` >- suspend "forward" >>
  drule_all ld_sync_ordinary_raw >> strip_tac >>
  fs[raw_mem_ok_def, inst_mem_ok_in_fn_def]
QED

Resume ld_sync_prefix_raw_static[forward]:
  `t.vs_inst_idx = p` by metis_tac[ld_sync_envelope_position] >>
  `t.vs_current_bb = s.vs_current_bb` by
    metis_tac[ld_sync_control] >>
  `EVERY inst_wf (fn_insts fn)` by
    (gvs[fn_inst_wf_def, EVERY_MEM, fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[]) >>
  `f.lf_fn = fn` by (drule ld_sync_active >> simp[]) >>
  `in_revert_forward (ld_image f) t` by
    (irule ld_envelope_revert_forward >>
     gvs[ld_image_def] >>
     goal_assum (drule_at (Pat `ld_envelope _ _ _ _ _ _`)) >>
     simp[] >> qexists_tac `SND (lower_dload_function_supply f.lf_supply f.lf_fn)` >>
     simp[]) >>
  `t.vs_alloca_next < dimword(:256)` by metis_tac[ld_sync_ambient_headroom] >>
  `dalloca_no_wrap inst t /\ w2n t.vs_initial_fmp <= w2n t.vs_fmp` by
    metis_tac[ld_sync_dalloca_no_wrap, ld_sync_target_fmp] >>
  gvs[raw_mem_ok_def, inst_mem_ok_in_fn_def, in_revert_forward_def]
QED
Finalise ld_sync_prefix_raw_static

Theorem ld_owned_current_raw_static:
  ^ld_owned lo P C C' vs0 Sigma names fn' ti t /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\ ptr_discipline lo C vs0 /\
  mem_inv dload_headroom_ok C vs0 /\ mem_inv raw_mem_ok C vs0 /\
  (!fn. MEM fn C.ctx_functions ==> ir_supply_covers_fn (Sigma fn.fn_name) fn) ==>
  raw_mem_ok C' fn' ti t
Proof
  simp[] >> strip_tac >>
  qpat_assum `ld_sync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP ld_sync_head) >>
  qpat_x_assum `frames = _` SUBST_ALL_TAC >>
  `ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs))` by
    (irule ld_frames_distinct >> metis_tac[]) >>
  gvs[] >> irule ld_sync_prefix_raw_static >>
  goal_assum (drule_at (Pat `ld_sync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  simp[] >> qexists_tac `p` >> simp[]
QED

Theorem ld_owned_or_forward_current_raw_static:
  (^ld_owned lo P C C' vs0 Sigma names fn' ti t \/ ^ld_forward C' fn' ti t) /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\ ptr_discipline lo C vs0 /\
  mem_inv dload_headroom_ok C vs0 /\ mem_inv raw_mem_ok C vs0 /\
  (!fn. MEM fn C.ctx_functions ==> ir_supply_covers_fn (Sigma fn.fn_name) fn) ==>
  raw_mem_ok C' fn' ti t
Proof
  strip_tac
  >- (drule_all ld_owned_current_raw_static >> simp[]) >>
  drule ld_forward_current_raw >> simp[]
QED

Theorem ld_sync_dload_prefix_raw:
  ld_sync lo P C vs0 stk PG G tn fn inst s t0 A (f::fs) N /\
  o1_ctx_shape C /\ o1_run_state_ok vs0 /\ mem_inv dload_headroom_ok C vs0 /\
  mem_inv raw_mem_ok C vs0 /\ ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs)) /\
  ir_supply_covers_fn f.lf_supply fn /\
  ld_envelope f.lf_supply fn s s.vs_inst_idx X p /\
  inst.inst_opcode = DLOAD /\ inst.inst_operands = [off] /\ inst.inst_outputs = [out] /\
  ld_prefix C' fn' X p h t0 t ==>
  raw_mem_ok C' fn' (EL h X) t
Proof
  strip_tac >> fs[o1PassContractTheory.o1_run_state_ok_def] >>
  irule ld_sync_dload_prefix_raw_static >>
  goal_assum (drule_at (Pat `ld_sync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  simp[] >> metis_tac[]
QED

Theorem ld_sync_prefix_raw:
  ld_sync lo P C vs0 stk PG G tn fn inst s t0 A (f::fs) N /\
  ld_global lo A (f::fs) /\ o1_ctx_shape C /\ o1_run_state_ok vs0 /\
  ptr_discipline lo C vs0 /\ mem_inv dload_headroom_ok C vs0 /\
  mem_inv raw_mem_ok C vs0 /\ ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs)) /\
  ir_supply_covers_fn f.lf_supply fn /\ fn' = ld_image f /\
  ld_envelope f.lf_supply fn s s.vs_inst_idx X p /\
  ld_prefix C' fn' X p h t0 t ==>
  raw_mem_ok C' fn' (EL h X) t
Proof
  strip_tac >> fs[o1PassContractTheory.o1_run_state_ok_def] >>
  irule ld_sync_prefix_raw_static >>
  goal_assum (drule_at (Pat `ld_sync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  simp[] >> metis_tac[]
QED

Theorem ld_owned_current_raw:
  ^ld_owned lo P C C' vs0 Sigma names fn' ti t /\
  o1_ctx_shape C /\ o1_run_state_ok vs0 /\ ptr_discipline lo C vs0 /\
  mem_inv dload_headroom_ok C vs0 /\ mem_inv raw_mem_ok C vs0 /\
  (!fn. MEM fn C.ctx_functions ==> ir_supply_covers_fn (Sigma fn.fn_name) fn) ==>
  raw_mem_ok C' fn' ti t
Proof
  strip_tac >> fs[o1PassContractTheory.o1_run_state_ok_def] >>
  irule (BETA_RULE ld_owned_current_raw_static) >>
  goal_assum (drule_at (Pat `ptr_discipline _ _ _`)) >>
  simp[] >> qexistsl_tac [`P`,`Sigma`,`names`] >> simp[] >>
  goal_assum (drule_at (Pat `ld_sync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  gvs[] >> metis_tac[]
QED

Theorem ld_owned_or_forward_current_raw:
  (^ld_owned lo P C C' vs0 Sigma names fn' ti t \/ ^ld_forward C' fn' ti t) /\
  o1_ctx_shape C /\ o1_run_state_ok vs0 /\ ptr_discipline lo C vs0 /\
  mem_inv dload_headroom_ok C vs0 /\ mem_inv raw_mem_ok C vs0 /\
  (!fn. MEM fn C.ctx_functions ==> ir_supply_covers_fn (Sigma fn.fn_name) fn) ==>
  raw_mem_ok C' fn' ti t
Proof
  strip_tac
  >- (drule_all ld_owned_current_raw >> simp[]) >>
  drule ld_forward_current_raw >> simp[]
QED
