(*
 * Scratch statement: an access of the readonly pass's own input that overlaps
 * a located copy's source read is a write the pass's alias analysis pairs with
 * that read.  STATED, NOT PROVED.
 *
 * C is the context the readonly pass observes at one name.  Its shape, its
 * reachability, mem_inv raw_mem_ok and the pointer row are conclusions of
 * o2_ircf_name_src_run (o2WalkSrcInv), the row through
 * ptr_discipline_of_run_ok and fn_ptr_ok_o2.  Position 24 has the last two
 * from o2_prefix_forwarding.  The conclusion is the alias premise of
 * ricf_event_intervening_endpoint_exclusion.
 *)
Theory o2RicfAlignmentScratch
Ancestors
  readonlyInvokeCopyFwdProtectionLifetime readonlyInvokeCopyFwdProtection
  readonlyInvokeCopyFwdHistory readonlyInvokeCopyFwdPlan
  invokeCopyFwdCommonDefs
  o2DallocaRootIsolationDefs o2WalkSrcInv o2PtrProvenance o2DsePair
  o2PtrRunDriver frameAllocationOwnership
  o2PtrRow taintAgreeReadWindow ptrDiscipline o2PassContract o1PassContract
  unitMemInv contextCodegenRel codegenRel cfgWf venomWf
  memAliasDefs basePtrDefs venomEffects venomExecSemantics venomState venomInst
  list pred_set finite_map

Triviality ricf_visit_prefix_frames:
  !C root RPG RG RT rs pre PG G tn fn s.
    ricf_visit_prefix C root RPG RG RT rs pre PG G tn fn s ==>
    !vs stk.
      (!i. active_inst root i rs ==> frame_reachable F vs C stk RPG RG RT root i rs) ==>
      !i. active_inst fn i s ==> frame_reachable F vs C (pre ++ stk) PG G tn fn i s
Proof
  ho_match_mp_tac ricf_visit_prefix_ind >> rw[]
  >- (once_rewrite_tac[GSYM mode_step_taint_false] >> irule frame_reachable_next >> simp[] >> metis_tac[])
  >- (irule frame_reachable_block >> simp[] >> metis_tac[])
  >- (rename1 `active_inst fn call_inst s` >>
      `frame_reachable F vs C (pre ++ stk) PG G tn fn call_inst s` by metis_tac[] >>
      drule frame_reachable_call >> simp[] >> metis_tac[])
  >- (irule frame_reachable_ret >> simp[] >> metis_tac[])
QED

(* The states a visit prefix passes from a reachable copy are reachable in the
   same frame.  STATED, NOT PROVED. *)
Theorem ricf_visit_prefix_reachable:
  frame_reachable F vs C stk PG G0 tn0 fn copy t /\
  ~is_terminator copy.inst_opcode /\ copy.inst_opcode <> INVOKE /\
  step_inst fuel C copy t = OK t' /\
  ricf_visit_prefix C fn PG (step_prov PG G0 copy t') (step_taint copy t t' tn0)
    (t' with vs_inst_idx := SUC t.vs_inst_idx) [] PG G tn fn s /\
  active_inst fn inst s ==>
  frame_reachable F vs C stk PG G tn fn inst s
Proof
  strip_tac >> drule ricf_visit_prefix_frames >> simp[] >> disch_then irule >> simp[] >>
  rpt strip_tac >> once_rewrite_tac[GSYM mode_step_taint_false] >> irule frame_reachable_next >> simp[] >>
  metis_tac[o1LowerDloadGhostTheory.frame_reachable_active_inst]
QED

(* What a pointer operand of inst points into, when the analysis answers one
   root and no untracked one: the latest event of a DALLOCA root, or the
   frame's own cache entry of an ALLOCA root. *)
Definition ricf_site_regions_def:
  ricf_site_regions vs C stk PG G tn fn inst s <=>
    !hs h v a aid off.
      frame_history vs C stk PG G tn fn inst s hs h /\
      MEM (Var v) inst.inst_operands /\ lookup_var v s = SOME a /\
      bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v =
        [Ptr (Allocation aid) off] /\
      ~bp_may_include_untracked_root (dfg_build_function fn)
         (bp_analyze (cfg_analyze fn) fn) [] v ==>
      if allocation_is_dynamic (dfg_build_function fn) (Allocation aid) then
        ?i root pre b size_op size_word.
          bp_latest_dynamic_root_event h aid = SOME i /\
          EL i h = (root,pre) /\ bp_dynamic_root_event h i aid b /\
          b < dimword (:256) /\ root.inst_opcode = DALLOCA /\
          root.inst_operands = [size_op] /\
          eval_operand size_op pre = SOME size_word /\
          FLOOKUP G v = SOME (b,venomLayout$ceil32 (w2n size_word)) /\
          (!k. off = SOME k ==> a = n2w (b + k))
      else
        ?b sz.
          FLOOKUP s.vs_allocas aid = SOME (b,sz) /\
          FLOOKUP G v = SOME (b,sz) /\
          (!k. off = SOME k ==> a = n2w (b + k))
End

(* The supplier where the entry is not static.  STATED, NOT PROVED: the dynamic
   arm is bp_latest_dalloca_provenance_at_tracked_use, the other arm
   dse_history_tracked_static. *)
Theorem ricf_site_regions_nonstatic:
  o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  mem_inv raw_mem_ok C vs /\ EVERY (o2_ptr_ok P) C.ctx_functions /\
  wf_ssa fn /\ inst.inst_opcode <> PHI ==>
  ricf_site_regions vs C stk PG G tn fn inst s
Proof
  simp[ricf_site_regions_def] >> rpt strip_tac >>
  Cases_on `allocation_is_dynamic (dfg_build_function fn) (Allocation aid)` >> simp[]
  >- (mp_tac (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`,
       `dfg` |-> `dfg_build_function fn`] bp_latest_dalloca_provenance_at_tracked_use) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qspecl_then [`v`,`a`,`aid`,`off`] mp_tac) >> simp[]) >>
  drule dse_history_tracked_static >> disch_then (qspec_then `P` mp_tac) >>
  simp[] >> disch_then (qspecl_then [`fn`,`G`,`s`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`v`,`a`,`aid`,`off`,`[]`] mp_tac) >> simp[]
QED

(* A forwarded copy passed the pass's gate with its own source.
   STATED, NOT PROVED. *)
Theorem ricf_forwarded_source_not_dynamic[local]:
  ricf_event_ok e current /\
  (ricf_event_copy e current).inst_operands = [Var dst; src; sz] ==>
  ~ricf_dynamic_source e.rfe_ctx src
Proof
  strip_tac >>
  drule ricf_event_copy_shape >> strip_tac >>
  qpat_x_assum `ricf_event_ok e current` mp_tac >>
  simp[ricf_event_ok_def, readonlyInvokeCopyFwdDefsTheory.ricf_try_forward_def, GSYM ricf_event_copy_def] >>
  rpt CASE_TAC >> gvs[]
QED

Triviality ricf_function_trace_unchanged_defs:
  ricf_function_trace ctx0 fn cur /\ ssa_form fn /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  !inst v. inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> MCOPY /\
           inst.inst_opcode <> NOP ==>
    (dfg_get_def (dfg_build_function fn) v = SOME inst <=>
     dfg_get_def (dfg_build_function cur) v = SOME inst)
Proof
  strip_tac >> drule ricf_function_trace_edit >> simp[] >> strip_tac >>
  drule ricf_function_trace_outputs >> strip_tac >>
  `!inst. inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> MCOPY /\
          inst.inst_opcode <> NOP ==>
     (MEM inst (fn_insts fn) <=> MEM inst (fn_insts cur))` by
    (drule ricf_function_edit_insts >>
     simp[LIST_REL_EL_EQN] >> strip_tac >> rpt strip_tac >>
     simp[MEM_EL] >> eq_tac >> strip_tac >>
     qexists_tac `n` >> simp[] >>
     first_x_assum (qspec_then `n` mp_tac) >>
     simp[ricf_inst_edit_def] >> rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >> eq_tac >> strip_tac
  >- (drule dfgAnalysisPropsTheory.dfg_build_function_correct >> strip_tac >>
      `MEM inst (fn_insts cur)` by metis_tac[] >>
      drule_all dfgAnalysisPropsTheory.dfg_build_function_defs_complete >> strip_tac >>
      drule dfgAnalysisPropsTheory.dfg_build_function_correct >> strip_tac >>
      drule_all ricf_function_output_origin >> strip_tac >>
      `old = inst` by (irule allocaRemapSSATheory.ssa_unique_output >> metis_tac[]) >>
      gvs[ricf_inst_edit_def]) >>
  drule dfgAnalysisPropsTheory.dfg_build_function_correct >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[] >>
  drule_all dfgAnalysisPropsTheory.dfg_build_function_defs_complete >> strip_tac >>
  drule dfgAnalysisPropsTheory.dfg_build_function_correct >> strip_tac >>
  `inst' = inst` by (irule allocaRemapSSATheory.ssa_unique_output >> metis_tac[]) >>
  gvs[]
QED

Triviality ricf_untracked_root_graph:
  !left bp visited v.
  (!x. bp_get_ptrs bp x <> [] ==>
    OPTREL (\i j. i.inst_opcode = j.inst_opcode /\
      (MEM i.inst_opcode [PHI; ASSIGN; ADD; SUB] ==>
       i.inst_operands = j.inst_operands))
      (dfg_get_def left x) (dfg_get_def right x)) ==>
  bp_may_include_untracked_root left bp visited v =
  bp_may_include_untracked_root right bp visited v
Proof
  mp_tac bp_may_include_untracked_root_ind >>
  CONV_TAC (LAND_CONV (SIMP_CONV (bool_ss ++ simpLib.type_ssfrag ``:opcode`` ++
      simpLib.type_ssfrag ``:operand``) [GSYM AND_IMP_INTRO])) >>
  disch_then (ho_match_mp_tac) >>
  rpt gen_tac >> rpt strip_tac >>
  Cases_on `MEM v visited \/ bp_get_ptrs bp v = []`
  >- (ONCE_REWRITE_TAC[bp_may_include_untracked_root_def] >>
      qpat_assum `MEM v visited \/ bp_get_ptrs bp v = []`
        (fn th => REWRITE_TAC [th])) >>
  `bp_get_ptrs bp v <> [] /\ ~MEM v visited` by fs[] >>
  Cases_on `dfg_get_def left v` >> Cases_on `dfg_get_def right v` >>
  qpat_assum `!x. bp_get_ptrs bp x <> [] ==> _`
    (mp_tac o UNDISCH o Q.SPEC `v`) >>
  qpat_assum `dfg_get_def left v = _` (fn th => REWRITE_TAC [th]) >>
  qpat_assum `dfg_get_def right v = _` (fn th => REWRITE_TAC [th]) >>
  REWRITE_TAC[optionTheory.OPTREL_def] >> BETA_TAC >> rpt strip_tac >> fs[] >>
  ONCE_REWRITE_TAC[bp_may_include_untracked_root_def] >>
  qpat_assum `dfg_get_def left v = _` (fn th => REWRITE_TAC [th]) >>
  qpat_assum `dfg_get_def right v = _` (fn th => REWRITE_TAC [th]) >>
  REWRITE_TAC [ASSUME ``~(MEM v visited \/ bp_get_ptrs bp v = [])``,
               optionTheory.option_case_def, LET_THM] >>
  rpt strip_tac >>
  BETA_TAC >>
  rename1 `dfg_get_def left v = SOME i` >>
  rename1 `dfg_get_def right v = SOME j` >>
  `j.inst_opcode = i.inst_opcode` by metis_tac[] >>
  qpat_assum `j.inst_opcode = i.inst_opcode` (fn th => REWRITE_TAC [th]) >>
  Cases_on `i.inst_opcode` >>
  qpat_assum `i.inst_opcode = _` (fn th => REWRITE_TAC [th,opcode_case_def]) >>
  simp[NoAsms] >>
  qpat_assum `_ ==> i.inst_operands = j.inst_operands`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> strip_tac >>
  qpat_x_assum `!x. bp_get_ptrs bp x <> [] ==> _` kall_tac >>
  qpat_assum `i.inst_operands = j.inst_operands`
    (fn th => REWRITE_TAC [inst_uses_def, th]) >>
  fs[inst_uses_def] >>
  simp[EXISTS_MEM] >> rpt CASE_TAC >> gvs[] >> metis_tac[]
QED

Triviality ricf_trace_graph_producers:
  ricf_function_trace ctx0 fn cur /\ ssa_form fn /\ fn_inst_wf fn /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) ==>
  !v. OPTREL (\i j. i.inst_opcode = j.inst_opcode /\
      (MEM i.inst_opcode [PHI; ASSIGN; ADD; SUB] ==>
       i.inst_operands = j.inst_operands))
      (dfg_get_def (dfg_build_function fn) v)
      (dfg_get_def (dfg_build_function cur) v)
Proof
  strip_tac >> drule ricf_function_trace_edit >> simp[] >> strip_tac >>
  drule ricf_function_trace_outputs >> strip_tac >> gen_tac >>
  Cases_on `dfg_get_def (dfg_build_function cur) v` >> Cases_on `dfg_get_def (dfg_build_function fn) v` >>
  simp[optionTheory.OPTREL_def]
  >- (drule dfgAnalysisPropsTheory.dfg_build_function_correct >> strip_tac >>
      rename1 `MEM i (fn_insts fn)` >>
      `inst_wf i` by fs[fmpStepStructuralTheory.fn_inst_wf_fn_insts, EVERY_MEM] >>
      `i.inst_opcode <> MCOPY /\ i.inst_opcode <> NOP` by
        (rpt strip_tac >> fs[inst_wf_def]) >>
      Cases_on `i.inst_opcode = INVOKE` >-
        (`?b j. b < LENGTH fn.fn_blocks /\ j < LENGTH (EL b fn.fn_blocks).bb_instructions /\
                 i = EL j (EL b fn.fn_blocks).bb_instructions` by
           metis_tac[venomFnInstsProofsTheory.fn_insts_mem_block,MEM_EL] >>
         `(EL j (EL b cur.fn_blocks).bb_instructions).inst_outputs = i.inst_outputs` by
           metis_tac[readonlyInvokeCopyFwdExecutionShapeTheory.ricf_execution_function_invoke_outputs] >>
         `MEM (EL j (EL b cur.fn_blocks).bb_instructions) (fn_insts cur)` by
           (fs[ricf_function_edit_def,LIST_REL_EL_EQN,ricf_block_edit_def] >>
            qpat_x_assum `!n. n < LENGTH fn.fn_blocks ==> _` (qspec_then `b` mp_tac) >> simp[] >> strip_tac >>
            irule venomFnInstsProofsTheory.MEM_fn_insts >> qexists_tac `EL b cur.fn_blocks` >>
            metis_tac[EL_MEM]) >>
         `MEM v (EL j (EL b cur.fn_blocks).bb_instructions).inst_outputs` by fs[] >>
         mp_tac (Q.SPECL [`cur`,`v`,`EL j (EL b cur.fn_blocks).bb_instructions`]
                          dfgAnalysisPropsTheory.dfg_build_function_defs_complete) >> simp[]) >>
      drule_all ricf_function_trace_unchanged_defs >> disch_then (qspec_then `v` mp_tac) >> simp[]) >>
  qpat_assum `dfg_get_def (dfg_build_function cur) v = SOME _`
    (mp_tac o MATCH_MP dfgAnalysisPropsTheory.dfg_build_function_correct) >> strip_tac >>
  drule_all ricf_function_output_origin >> strip_tac
  >- (drule_all dfgAnalysisPropsTheory.dfg_build_function_defs_complete >> fs[]) >>
  qpat_assum `dfg_get_def (dfg_build_function fn) v = SOME _`
    (mp_tac o MATCH_MP dfgAnalysisPropsTheory.dfg_build_function_correct) >> strip_tac >>
  rename1 `ricf_inst_edit old target` >>
  rename1 `dfg_get_def (dfg_build_function fn) v = SOME source` >>
  `old = source` by (irule allocaRemapSSATheory.ssa_unique_output >> metis_tac[]) >>
  `inst_wf old` by fs[fmpStepStructuralTheory.fn_inst_wf_fn_insts,EVERY_MEM] >>
  `old.inst_opcode <> MCOPY` by (strip_tac >> fs[inst_wf_def]) >>
  gvs[ricf_inst_edit_def] >> strip_tac >> fs[]
QED

Triviality ricf_dynamic_id_member:
  fn_inst_ids_distinct fn ==>
  (allocation_is_dynamic (dfg_build_function fn) (Allocation aid) <=>
   ?i. MEM i (fn_insts fn) /\ i.inst_id = aid /\ MEM i.inst_opcode [DALLOCA; BUMP])
Proof
  strip_tac >> simp[allocation_is_dynamic_def] >>
  Cases_on `dfg_get_inst_by_id (dfg_build_function fn) aid` >> simp[]
  >- (rpt strip_tac >> Cases_on `MEM i (fn_insts fn)` >> simp[] >>
      drule dfgCorrectnessProofTheory.dfg_build_function_ids_complete >> fs[]) >>
  drule dfgCorrectnessProofTheory.dfg_build_function_ids_sound >> strip_tac >>
  drule mmDfgProofsTheory.function_ids_key >> strip_tac >>
  metis_tac[venomFnInstsProofsTheory.fn_insts_id_unique]
QED

Triviality ricf_dynamic_id_edit:
  LIST_REL ricf_inst_edit xs ys ==>
  ((?i. MEM i xs /\ i.inst_id = aid /\ MEM i.inst_opcode [DALLOCA; BUMP]) <=>
   (?i. MEM i ys /\ i.inst_id = aid /\ MEM i.inst_opcode [DALLOCA; BUMP]))
Proof
  qid_spec_tac `ys` >> Induct_on `xs` >> Cases_on `ys` >> simp[] >>
  rpt strip_tac >> first_x_assum (qspec_then `t` mp_tac) >> simp[] >>
  simp[RIGHT_AND_OVER_OR,EXISTS_OR_THM] >> fs[ricf_inst_edit_def] >>
  metis_tac[]
QED

(* The round's graph answers as fn's at the two locations and at the copy's
   source root.  The supplier at 24.  STATED, NOT PROVED. *)
Theorem ricf_event_location_graph:
  ricf_located_event ctx0 fn log round b es prefix e current /\
  ctx0 = icf_build_ctx fn_meta fns rma fn /\
  o1_ctx_shape_at ShapeO2 C /\ MEM fn C.ctx_functions /\
  all_reachable fn /\ fn_inst_ids_distinct fn /\ ssa_form fn /\
  k < LENGTH current.bb_instructions /\
  Eff_MEMORY IN write_effects (EL k current.bb_instructions).inst_opcode ==>
  bp_get_read_location e.rfe_ctx.icf_dfg e.rfe_ctx.icf_bp
    (ricf_event_copy e current) AddrSp_Memory =
  bp_get_read_location (dfg_build_function fn) e.rfe_ctx.icf_bp
    (ricf_event_copy e current) AddrSp_Memory /\
  bp_get_write_location e.rfe_ctx.icf_dfg e.rfe_ctx.icf_bp
    (EL k current.bb_instructions) AddrSp_Memory =
  bp_get_write_location (dfg_build_function fn) e.rfe_ctx.icf_bp
    (EL k current.bb_instructions) AddrSp_Memory /\
  (!dst src sz p.
     (ricf_event_copy e (EL b fn.fn_blocks)).inst_operands = [Var dst; src; sz] /\
     bp_ptr_from_op e.rfe_ctx.icf_bp src = SOME p ==>
     (allocation_is_dynamic e.rfe_ctx.icf_dfg (ptr_base p) <=>
      allocation_is_dynamic (dfg_build_function fn) (ptr_base p)))
Proof
  strip_tac >> drule ricf_located_event_validation >> strip_tac >> gvs[] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn))` by metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct] >>
  `fn_inst_wf fn` by fs[o1_ctx_shape_at_def,EVERY_MEM,o1_fn_shape_at_def] >>
  drule_all ricf_trace_graph_producers >> strip_tac >>
  `!v. bp_may_include_untracked_root (dfg_build_function fn) (icf_build_ctx fn_meta fns rma fn).icf_bp [] v =
       bp_may_include_untracked_root (dfg_build_function round) (icf_build_ctx fn_meta fns rma fn).icf_bp [] v` by
    (gen_tac >> irule ricf_untracked_root_graph >> simp[]) >>
  `!ops. bp_segment_from_ops (dfg_build_function round) (icf_build_ctx fn_meta fns rma fn).icf_bp ops =
         bp_segment_from_ops (dfg_build_function fn) (icf_build_ctx fn_meta fns rma fn).icf_bp ops` by
    (gen_tac >> simp[bp_segment_from_ops_def] >> Cases_on `ops.iao_ofst` >> simp[]) >>
  simp[bp_get_read_location_def,bp_get_write_location_def] >>
  drule ricf_function_trace_edit >> simp[] >> strip_tac >>
  drule ricf_function_edit_ids >> strip_tac >>
  `fn_inst_ids_distinct round` by fs[fn_inst_ids_distinct_def,GSYM venomFnInstsProofsTheory.fn_insts_blocks_map_id,GSYM fn_insts_def] >>
  rpt strip_tac >> Cases_on `ptr_base p` >> simp[ricf_dynamic_id_member] >>
  rename1 `ptr_base p = Allocation aid` >>
  drule ricf_function_edit_insts >>
  disch_then (assume_tac o SYM o MATCH_MP (Q.INST [`aid` |-> `aid`] ricf_dynamic_id_edit)) >>
  fs[]
QED

(* frame_dalloca_floor (frameAllocationOwnership) from the run part of the
   discipline alone.  STATED, NOT PROVED. *)
Theorem frame_dalloca_floor_run_ok:
  frame_reachable F vs0 ctx stk PG G tn fn inst s /\ ptr_run_ok F lo ctx vs0 /\
  ctx_has_dalloca ctx /\ inst.inst_opcode = DALLOCA /\
  step_inst fuel ctx inst s = OK s' /\ inst.inst_outputs = [out] /\
  lookup_var out s' = SOME b ==>
  w2n vs0.vs_initial_fmp <= w2n b
Proof
  strip_tac >>
  `b = s.vs_fmp` by metis_tac[resolved_dalloca_output] >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs0 ctx stk PG G tn fn inst s` by
    (drule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `allocas_below_fmp s` by (fs[ptr_run_ok_def] >> metis_tac[]) >>
  `s.vs_initial_fmp = vs0.vs_initial_fmp` by
    metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
  gvs[allocas_below_fmp_def]
QED

(* An ALLOCA root's cache entry, at the copy's state, ends below every DALLOCA
   root's event in the write's history.  STATED, NOT PROVED. *)
Theorem ricf_static_dynamic_regions_apart[local]:
  ptr_discipline_of F (\P fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn) lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    stk0 PG0 G0 tn0 fn0 copy t /\
  FLOOKUP t.vs_allocas aid1 = SOME (b1,z1) /\
  frame_history vs C stk PG G tn fn inst s hs h /\
  EL i h = (root,pre) /\ bp_dynamic_root_event h i aid2 b2 /\
  b2 < dimword (:256) /\ root.inst_opcode = DALLOCA ==>
  b1 + z1 <= b2
Proof
  strip_tac >>
  `ptr_run_ok F lo C vs` by fs[ptr_discipline_of_run_ok] >>
  qpat_x_assum `bp_dynamic_root_event _ _ _ _` mp_tac >>
  simp[basePtrProofsTheory.bp_dynamic_root_event_def] >> strip_tac >> gvs[] >>
  drule_all frame_history_observation_reachable >> strip_tac >>
  `MEM fn C.ctx_functions /\ MEM root (fn_insts fn)` by
    metis_tac[ptrSafeRunTheory.frame_reachable_functions_member,
              o1LowerDloadGhostTheory.frame_reachable_active_inst,
              contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `ctx_has_dalloca C` by (simp[ctx_has_dalloca_def,EXISTS_MEM] >> metis_tac[]) >>
  `allocas_below_fmp t` by (fs[ptr_run_ok_def] >> metis_tac[]) >>
  `t.vs_initial_fmp = vs.vs_initial_fmp` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,
              ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
  `b1 + z1 <= w2n vs.vs_initial_fmp` by (fs[allocas_below_fmp_def] >> metis_tac[]) >>
  `root.inst_outputs = [out]` by
    fs[bp_inst_output_def,inst_output_def,AllCaseEqs()] >>
  `step_inst 0 C root pre = OK t'` by simp[step_inst_non_invoke] >>
  `w2n vs.vs_initial_fmp <= w2n (n2w b2 : 256 word)` by
    metis_tac[frame_dalloca_floor_run_ok] >>
  `w2n (n2w b2 : 256 word) = b2` by metis_tac[wordsTheory.w2n_n2w,arithmeticTheory.LESS_MOD] >>
  fs[] >> decide_tac
QED

Theorem ricf_intervening_write_aliased:
  ricf_located_event ctx0 fn log round b es prefix e current /\
  ctx0 = icf_build_ctx fn_meta fns rma fn /\
  copy = ricf_event_copy e (EL b fn.fn_blocks) /\
  o1_ctx_shape_at ShapeO2 C /\ all_reachable fn /\ fn_inst_ids_distinct fn /\
  vs.vs_allocas = FEMPTY /\ mem_inv raw_mem_ok C vs /\
  ptr_discipline_of F (\P fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn) lo C vs /\
  (?P. o2_ptr_ok P fn /\ dalloca_roots_isolated P fn) /\
  scfg_opcode_outputs_single {ALLOCA; DALLOCA} fn /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    stk PG G0 tn0 fn copy t /\
  t.vs_current_bb = (EL b fn.fn_blocks).bb_label /\
  t.vs_inst_idx = e.rfe_index /\
  step_inst fuel C copy t = OK t' /\
  ricf_visit_prefix C fn PG (step_prov PG G0 copy t') (step_taint copy t t' tn0)
    (t' with vs_inst_idx := SUC t.vs_inst_idx) [] PG G tn fn s /\
  active_inst fn inst s /\
  ricf_site_regions vs C stk PG G0 tn0 fn copy t /\
  ricf_site_regions vs C stk PG G tn fn inst s /\
  bp_get_read_location e.rfe_ctx.icf_dfg e.rfe_ctx.icf_bp
    (ricf_event_copy e current) AddrSp_Memory =
  bp_get_read_location (dfg_build_function fn) e.rfe_ctx.icf_bp
    (ricf_event_copy e current) AddrSp_Memory /\
  bp_get_write_location e.rfe_ctx.icf_dfg e.rfe_ctx.icf_bp
    (EL s.vs_inst_idx current.bb_instructions) AddrSp_Memory =
  bp_get_write_location (dfg_build_function fn) e.rfe_ctx.icf_bp
    (EL s.vs_inst_idx current.bb_instructions) AddrSp_Memory /\
  (!dst src sz p.
     copy.inst_operands = [Var dst; src; sz] /\
     bp_ptr_from_op e.rfe_ctx.icf_bp src = SOME p ==>
     (allocation_is_dynamic e.rfe_ctx.icf_dfg (ptr_base p) <=>
      allocation_is_dynamic (dfg_build_function fn) (ptr_base p))) /\
  access_ok lo G0 fn copy t /\ ~in_revert_forward fn t /\
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
  Eff_MEMORY IN
    write_effects (EL s.vs_inst_idx current.bb_instructions).inst_opcode /\
  MEM (roff,rlen) (source_memory_read_ranges copy t) /\
  MEM (off,len) (source_memory_write_ranges inst s) /\
  roff <= byte /\ byte < roff + rlen /\ off <= byte /\ byte < off + len ==>
  ma_may_alias e.rfe_ctx.icf_aliases
    (bp_get_read_location e.rfe_ctx.icf_dfg e.rfe_ctx.icf_bp
      (ricf_event_copy e current) AddrSp_Memory)
    (bp_get_write_location e.rfe_ctx.icf_dfg e.rfe_ctx.icf_bp
      (EL s.vs_inst_idx current.bb_instructions) AddrSp_Memory)
Proof
  cheat
QED
