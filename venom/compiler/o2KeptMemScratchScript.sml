(*
 * Scratch, statements only: fmp_stage_kept_mem and its four operand helpers
 * over one frame of FmpLowering, without the whole-context stage.  Every
 * Theorem whose proof is `cheat` is a statement, not a result.
 *
 * A general form asks fmp_frame_rel_at and facts about the frame.  Two sides
 * supply those:
 *   O1  fmp_stage_ctx with fmp_stage_rel: each landed statement is a
 *       corollary (`_landed`, the landed text unchanged)
 *   O2  fmp_handoff_frame_pre (fmp_handoff_pre_kept_facts), which gives the
 *       range fact there (fmp_handoff_kept_mem)
 *)
Theory o2KeptMemScratch
Ancestors
  o2FmpHandoffFrame o2FmpHandoffOrdinary o2FmpLoweringHandoffDefs
  o2FmpSourceSites o2FmpBackward o2FmpFrameInvariant o2FmpSplice
  fmpStageCoverMemOperands fmpStageCoverMem fmpStageOpBase fmpStageRel
  fmpStageFocus fmpStageCoverBack fmpStageOpCode fmpRestoreCheck
  lowerDloadRangeTransport o1PassContract ptrDiscipline ptrStaticDiscipline
  o2PassContract fmpLowerSequenceExec fmpLedgerProps fmpRestoreEraseProps
  decodeStopReach frameContinuationReplay cfgWf contextActiveInstProps
  pointerConfinedDefs contextCodegenRel unitMemInv unitTransformDefs
  unitShapeDefs o2UnitShapeDefs memLocDefs venomWf venomInst venomState
  frameViewFacts lowerDloadDescriptorObservation
  pred_set finite_map words arithmetic rich_list list

(* ===== Shared hypotheses, spelt over landed definitions ===== *)

val frame = ``
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  !v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)``;

val operand = ``
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\
  MEM op inst.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v)``;

val access = ``
  opaque_use_ok fn /\ taint_ok fn tn inst s /\
  (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops)``;

val static_use = ``
  FDOM (G : string |-> num # num) SUBSET fn_pv P fn /\
  (inst.inst_opcode <> SETFMP ==> ptr_use_static_o2_ok P (fn_pv P fn) inst)``;

(* ===== General forms ===== *)

Theorem fmp_frame_operand_back:
  ^frame /\ ^operand /\ eval_operand op t = SOME y ==>
  ?x. eval_operand op s = SOME x /\
      fmp_value_rel sm (op_prov G op) (op_taint tn op) x y
Proof
  strip_tac >>
  `?x. eval_operand op s = SOME x` by
    (Cases_on `op`
     >- simp[eval_operand_def]
     >- (rename1 `MEM (Var v) inst.inst_operands` >>
         first_x_assum drule >>
         Cases_on `lookup_var v s` >> simp[eval_operand_def]) >>
     `s.vs_labels = t.vs_labels` by fs[fmp_frame_rel_at_def] >>
     gvs[eval_operand_def]) >>
  drule_all fmp_frame_operand_at >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem fmp_frame_clean_operand_equal:
  ^frame /\ ^operand /\ op_prov G op = NONE /\ op_taint tn op = {} ==>
  eval_operand op s = eval_operand op t
Proof
  strip_tac >>
  Cases_on `eval_operand op s` >> Cases_on `eval_operand op t` >> simp[]
  >- (drule_all fmp_frame_operand_back >> simp[])
  >- (drule_all fmp_frame_operand_at >> simp[]) >>
  drule_all fmp_frame_operand_at >>
  simp[fmp_value_rel_def] >> strip_tac >>
  metis_tac[o1LowerDloadRelocationKernelTheory.ld_value_agree_clean]
QED

Theorem fmp_frame_size_equal:
  ^frame /\ ^access /\ ^static_use /\ ops.iao_max_size = SOME szop ==>
  eval_operand szop s = eval_operand szop t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `szop` >- simp[eval_operand_def]
  >- (rename1 `ops.iao_max_size = SOME (Var v)` >>
      `inst.inst_opcode <> SETFMP` by
        (strip_tac >> fs[mem_read_ops_def, mem_write_ops_def]) >>
      `ptr_use_static_o2_ok P (fn_pv P fn) inst` by simp[] >>
      `v NOTIN fn_pv P fn` by
        (drule_all fmp_static_descriptor_size_nonpointer >> simp[]) >>
      `op_prov G (Var v) = NONE` by
        (gvs[op_prov_def, SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
      `MEM (Var v) inst.inst_operands` by
        (drule_all ld_descriptor_size_operand >> simp[]) >>
      `op_taint tn (Var v) = {}` by
        (drule_all ld_descriptor_size_clean >> simp[]) >>
      drule ld_descriptor_offset_operand >> strip_tac >>
      drule active_inst_mem_fn_insts >> strip_tac >>
      `!w. Var v = Var w ==> ~retpc_var fn w` by
        (simp[] >> irule ordinary_operand_not_retpc >> simp[] >>
         qexists_tac `inst` >> fs[]) >>
      `inst.inst_opcode <> PHI` by fs[] >>
      drule_all fmp_frame_clean_operand_equal >> simp[]) >>
  `s.vs_labels = t.vs_labels` by fs[fmp_frame_rel_at_def] >>
  simp[eval_operand_def]
QED

Theorem fmp_frame_offset_observation:
  ^frame /\ ^access /\ eval_operand ops.iao_ofst t = SOME y ==>
  ?x. eval_operand ops.iao_ofst s = SOME x /\
      fmp_value_rel sm (op_prov G ops.iao_ofst) {} x y
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst.inst_opcode <> SETFMP` by
    (strip_tac >> fs[mem_read_ops_def, mem_write_ops_def]) >>
  `op_taint tn ops.iao_ofst = {}` by
    (drule_all ld_descriptor_offset_clean >> simp[]) >>
  drule ld_descriptor_offset_operand >> strip_tac >>
  drule active_inst_mem_fn_insts >> strip_tac >>
  `!v. ops.iao_ofst = Var v ==> ~retpc_var fn v` by
    (gen_tac >> strip_tac >> irule ordinary_operand_not_retpc >> simp[] >>
     qexists_tac `inst` >> fs[]) >>
  `inst.inst_opcode <> PHI` by fs[] >>
  drule_all fmp_frame_operand_back >> simp[]
QED

Theorem fmp_frame_kept_mem:
  ^frame /\ ^static_use /\ opaque_use_ok fn /\ taint_ok fn tn inst s /\
  access_ok eom G fn inst s /\ ~in_revert_forward fn s /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> DRET ==>
  EVERY (\(off,len). len = 0 \/ off + len <= eom \/ fmp0 <= off)
    (inst_mem_ranges inst t)
Proof
  strip_tac >>
  `s.vs_labels = t.vs_labels` by fs[fmp_frame_rel_at_def] >>
  `!op y. MEM op inst.inst_operands /\ eval_operand op t = SOME y ==>
     ?x. eval_operand op s = SOME x` by
    (rpt strip_tac >> Cases_on `op`
     >- simp[eval_operand_def]
     >- (rename1 `MEM (Var v) inst.inst_operands` >>
         first_x_assum drule >> Cases_on `lookup_var v s` >> simp[eval_operand_def]) >>
     gvs[eval_operand_def]) >>
  `!ops szop. (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops) /\
       ops.iao_max_size = SOME szop ==> eval_operand szop s = eval_operand szop t` by
    metis_tac[fmp_frame_size_equal] >>
  drule_all ld_single_access_range_transport >> strip_tac >>
  simp[EVERY_MEM, pairTheory.FORALL_PROD] >>
  map_every qx_gen_tac [`off`, `len`] >> strip_tac >>
  `?ops x y.
     eval_operand ops.iao_ofst s = SOME x /\ eval_operand ops.iao_ofst t = SOME y /\
     off = w2n y /\
     ((mem_read_ops inst = SOME ops /\
       MEM (w2n x,len) (source_memory_read_ranges inst s)) \/
      (mem_write_ops inst = SOME ops /\
       MEM (w2n x,len) (source_memory_write_ranges inst s)))` by
    (fs[inst_mem_ranges_def] >> metis_tac[]) >>
  `fmp_value_rel sm (op_prov G ops.iao_ofst) {} x y` by
    metis_tac[fmp_frame_offset_observation, optionTheory.SOME_11] >>
  `len <> 0 /\ (eom < w2n x + len \/ op_prov G ops.iao_ofst <> NONE) ==>
    ?b z. op_prov G ops.iao_ofst = SOME (b,z) /\
          b <= w2n x /\ w2n x + len <= b+z` by
    (gvs[access_ok_def] >> rpt strip_tac >>
     `?v b z. ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (b,z) /\
               b <= w2n x /\ len + w2n x <= b+z` by metis_tac[] >>
     gvs[op_prov_def]) >>
  gvs[] >> drule fmp_value_range_covered_bounded >>
  disch_then drule >> disch_then drule >>
  disch_then (qspecl_then [`len`, `eom`] mp_tac) >> simp[]
QED

(* ===== The landed statements, text unchanged ===== *)

(* From fmp_frame_operand_back. *)
Theorem fmp_stage_operand_back_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  eval_operand op t = SOME y ==>
  ?x. eval_operand op s = SOME x /\
      fmp_value_rel sm (op_prov G op) (op_taint tn op) x y
Proof
  cheat
QED

(* From fmp_frame_clean_operand_equal. *)
Theorem fmp_stage_clean_operand_equal_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  op_prov G op = NONE /\ op_taint tn op = {} ==>
  eval_operand op s = eval_operand op t
Proof
  cheat
QED

(* From fmp_frame_size_equal. *)
Theorem fmp_stage_size_equal_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops) /\
  ops.iao_max_size = SOME szop ==>
  eval_operand szop s = eval_operand szop t
Proof
  cheat
QED

(* From fmp_frame_offset_observation. *)
Theorem fmp_stage_offset_observation_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops) /\
  eval_operand ops.iao_ofst t = SOME y ==>
  ?x. eval_operand ops.iao_ofst s = SOME x /\
      fmp_value_rel sm (op_prov G ops.iao_ofst) {} x y
Proof
  cheat
QED

(* From fmp_frame_kept_mem. *)
Theorem fmp_stage_kept_mem_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~in_revert_forward fn s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts ==>
  EVERY (\(off,len). len = 0 \/ off + len <= eom \/ fmp0 <= off)
    (inst_mem_ranges inst t)
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `inst.inst_opcode <> DRET /\ inst.inst_opcode <> PHI` by
    (drule_all fmp_stage_active_facts >> strip_tac >> fs[pre_fmp_opcode_def]) >>
  `wf_function fn /\ all_reachable fn /\ opaque_use_ok fn` by
    fs[o1_fn_shape_def, fn_shape_ok_def, make_ssa_input_ok_def] >>
  `!v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)` by
    metis_tac[fmp_stage_src_defined] >>
  `fn_static_o2_ptr_ok P fn` by fs[EVERY_MEM] >>
  `FDOM G SUBSET fn_pv P fn /\
   (inst.inst_opcode <> SETFMP ==> ptr_use_static_o2_ok P (fn_pv P fn) inst)` by
    metis_tac[fmp_stage_prov_support, fmp_static_use_retained] >>
  `lo < dimword (:256)` by metis_tac[fmp_mem_frontier_bound] >>
  `access_ok eom G fn inst s /\ taint_ok fn tn inst s` by metis_tac[] >>
  qpat_assum `fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_focus_iff]) >>
  fs[fmp_focus_rel_at_def] >>
  mp_tac (Q.INST [`eb` |-> `fmp_frame_base raw0 stk`,
    `elo` |-> `fmp_frame_lo fmp0 ts`] fmp_frame_kept_mem) >>
  asm_simp_tac bool_ss [] >> simp[]
QED

(* ===== The O2 frame precondition ===== *)

(* The readings consumed so far and those left make up the list that the
   static invariant is stated for. *)
val filling = ``
  (fr.hfr_filling = p ++ zs0 \/
   zs0 = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p))``;

Triviality fmp_entry_context_frame_bound:
  fn_is_context_entry ctx fn /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tv s t ==>
  lo < dimword (:256)
Proof
  simp[fmp_frame_rel_at_def] >> strip_tac >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[]
  >- (drule fmp_frontier_rel_le >> metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]) >>
  Cases_on `fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` >>
  gvs[]
  >- (drule fmp_frontier_rel_le >> metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]) >>
  rename1 `fmp_ledger_ok _ _ _ _ regions` >>
  Cases_on `regions` >> gvs[fmp_stage_frontier_def, fmp_ledger_ok_def] >>
  drule fmp_frontier_rel_le >> metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]
QED

Triviality fmp_kept_ptr_state_readings:
  ptr_state_ok eom G tn fn inst (s with vs_gas_readings := zs) ==>
  access_ok eom G fn inst s /\ taint_ok fn tn inst s
Proof
  `!op. eval_operand op (s with vs_gas_readings := zs) = eval_operand op s` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  `source_memory_read_ranges inst (s with vs_gas_readings := zs) =
    source_memory_read_ranges inst s /\
   codegenRel$source_memory_write_ranges inst (s with vs_gas_readings := zs) =
    codegenRel$source_memory_write_ranges inst s` by
    simp[source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def,
         memory_range_of_operands_def, dret_memory_read_ranges_def,
         codegenRelTheory.fixed_source_write_range_def,
         codegenRelTheory.sized_source_write_range_def] >>
  simp[ptr_state_ok_def, access_ok_def, taint_ok_def, in_revert_forward_def] >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* What the general forms ask, at fr's function. *)
Theorem fmp_handoff_pre_kept_facts:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn inst s t /\ ^filling /\
  ~decode_stop G tn fr.hfr_fn s /\ inst.inst_opcode <> PHI ==>
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  opaque_use_ok fr.hfr_fn /\ active_inst fr.hfr_fn inst s /\
  inst.inst_opcode <> DRET /\
  (!v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)) /\
  (?seed.
     fmp_frame_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed sm
       (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp)
       (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack) fr.hfr_entry_lo lo
       restored fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn.t_var s t) /\
  fmp_sites_ok sm (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) lo
    s.vs_fmp /\ lo < dimword (:256) /\
  access_ok fr.hfr_eom G fr.hfr_fn inst s /\ taint_ok fr.hfr_fn tn inst s /\
  ?P. FDOM G SUBSET fn_pv P fr.hfr_fn /\
      (inst.inst_opcode <> SETFMP ==>
         ptr_use_static_o2_ok P (fn_pv P fr.hfr_fn) inst)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `o1_fn_shape_at ShapeO2 fr.hfr_source fr.hfr_fn` by
    fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  `opaque_use_ok fr.hfr_fn` by fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `MEM inst (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `inst.inst_opcode <> DRET` by
    (drule_all pre_fmp_syntax_ok_opcode >> simp[pre_fmp_opcode_def] >> strip_tac >> gvs[]) >>
  `!v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)` by
    (rpt strip_tac >> drule_all fmp_stretch_src_defined >> simp[]) >>
  `fmp_handoff_reach fr p inst G tn s` by fs[fmp_handoff_frame_pre_def] >>
  drule_all fmp_handoff_reach_fixed >> strip_tac >>
  `fmp_stage_input D fr.hfr_source
     (fmp_src_root fr.hfr_root fr.hfr_raw_fmp fr.hfr_filling) /\
   max_live_eom fr.hfr_source = SOME fr.hfr_eom` by fs[fmp_stretch_root_def] >>
  qpat_x_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def]) >>
  rename1 `EVERY (fn_static_o2_ptr_ok ptrs) fr.hfr_source.ctx_functions` >>
  `~decode_stop G tn fr.hfr_fn (s with vs_gas_readings := zs0)` by
    simp[decode_stop_gas_readings] >>
  `ptr_state_ok fr.hfr_eom G tn fr.hfr_fn inst (s with vs_gas_readings := zs0)` by
    metis_tac[optionTheory.SOME_11] >>
  drule fmp_kept_ptr_state_readings >> strip_tac >>
  `FDOM G SUBSET fn_pv ptrs fr.hfr_fn` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `ptrs` mp_tac) >> simp[]) >>
  `inst.inst_opcode <> SETFMP ==> ptr_use_static_o2_ok ptrs (fn_pv ptrs fr.hfr_fn) inst` by
    (strip_tac >> irule fmp_static_use_retained >> fs[EVERY_MEM]) >>
  qpat_x_assum `fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
    _ _ _ _ _ lo restored fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn s t fl`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `fmp_frame_base (w2n fr.hfr_raw_fmp) stk =
   fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack` by
    metis_tac[fmp_stack_gas_variant_base] >>
  pop_assum (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  `lo < dimword (:256)` by
    (Cases_on `fn_is_context_entry fr.hfr_source fr.hfr_fn`
     >- (`fn_is_context_entry fr.hfr_context fr.hfr_fn` by fs[fmp_stretch_frame_inv_def] >>
         metis_tac[fmp_entry_context_frame_bound]) >>
     `fr.hfr_entry_lo < dimword (:256)` by
       (fs[fmp_stretch_frame_inv_def] >> drule fmp_frontier_rel_le >>
        metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]) >>
     `fmp_frame_rel sm (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp)
       (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack) fr.hfr_entry_lo lo
       restored fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn.t_var s t` by
       (simp[fmp_frame_rel_at_iff] >> qexistsl_tac
          [`fr.hfr_infos`, `fr.hfr_context`, `fr.hfr_runner`, `seed`] >> simp[]) >>
     drule fmp_frame_frontier_bound >> metis_tac[]) >>
  simp[] >> conj_tac >- (qexists_tac `seed` >> simp[]) >>
  qexists_tac `ptrs` >> simp[]
QED

(* From fmp_frame_kept_mem and fmp_handoff_pre_kept_facts. *)
Theorem fmp_handoff_kept_mem:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn inst s t /\ ^filling /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  inst.inst_opcode <> PHI ==>
  EVERY (\(off,len). len = 0 \/ off + len <= fr.hfr_eom \/
                     w2n fr.hfr_root.vs_initial_fmp <= off)
    (inst_mem_ranges inst t)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_handoff_pre_kept_facts >> strip_tac >>
  rename1 `fmp_frame_rel_at _ _ _ seed _ _ _ _ _ _ _ _ _ _ _ _ _ _` >>
  mp_tac (Q.INST [`fn` |-> `fr.hfr_fn`, `fn'` |-> `fr.hfr_fn'`,
    `infos` |-> `fr.hfr_infos`, `ctx` |-> `fr.hfr_context`,
    `runner` |-> `fr.hfr_runner`, `PG` |-> `fr.hfr_params`,
    `fmp0` |-> `w2n fr.hfr_root.vs_initial_fmp`, `raw0` |-> `w2n fr.hfr_raw_fmp`,
    `eb` |-> `fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack`,
    `elo` |-> `fr.hfr_entry_lo`, `eom` |-> `fr.hfr_eom`]
    fmp_frame_kept_mem) >>
  asm_simp_tac bool_ss [] >> simp[]
QED
