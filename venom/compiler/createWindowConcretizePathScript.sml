Theory createWindowConcretizePath
Ancestors
  createWindowConcretizeTrial createWindowTrial
  concretizePtrOpaqueRetpc concretizePtrRequestHistory concretizePtrPrefixLedger
  concretizePtrValueTransport concretizePtrPairedPrefix concretizePtrAllocationTransport
  concretizePtrTaintContent concretizePtrSharedFields concretizeLocalBlockEnd
  concretizePtrProductionCoverage concretizePtrBPOrigins concretizeAnalysisScanCoverage
  concretizeAnalysisWriteSafety concretizeMemLocDefs concretizeAnalysisLivenessTransfer
  concretizePtrExecutedCoverage staticLayoutAllocatorProofs concretizePtrSourceOwnership
  concretizePtrStructuralTrace concretizePtrStructuralTranscript concretizePtrActivationBirths
  pointerClosure contextCodegenRel ptrDiscipline venomExecSemantics codegenRel
  venomState venomInst venomEffects venomWf memLocDefs unitMemInv basePtrDefs
  finite_map pred_set list words arithmetic

Definition window_visible_state_def:
  window_visible_state hidden s =
    s with vs_vars := DRESTRICT s.vs_vars (COMPL hidden)
End

Definition window_paired_values_def:
  window_paired_values births positions hidden TG tn f g s t <=>
    ptr_mixed_vars births positions TG tn f g
      (window_visible_state hidden s) (window_visible_state hidden t)
End

Theorem window_paired_values_hide:
  window_paired_values births positions hidden TG tn f g s t ==>
  window_paired_values births positions (hidden UNION outputs)
    (DRESTRICT TG (COMPL outputs))
    (tn with t_var := DRESTRICT tn.t_var (COMPL outputs)) f g
    (s with vs_inst_idx := si) (t with vs_inst_idx := ti)
Proof
  simp[window_paired_values_def, ptr_mixed_vars_pointwise, window_visible_state_def,
       lookup_var_def, FLOOKUP_DRESTRICT, op_taint_def] >>
  strip_tac >> gen_tac >> first_x_assum (qspec_then `x` mp_tac) >>
  Cases_on `x IN outputs` >> simp[ptr_lookup_transport_def]
QED

Theorem window_paired_values_all:
  window_paired_values births positions {} TG tn f g s t <=>
  ptr_mixed_vars births positions TG tn f g s t
Proof
  simp[window_paired_values_def, window_visible_state_def, DRESTRICT_UNIV]
QED

Theorem window_ledger_hide:
  ptr_ledger_erases dyn births TG G ==>
  ptr_ledger_erases dyn births (DRESTRICT TG (COMPL outputs))
    (DRESTRICT G (COMPL outputs))
Proof
  simp[ptr_ledger_erases_def, FLOOKUP_DRESTRICT] >> strip_tac >>
  conj_tac >> rpt strip_tac >> Cases_on `v IN outputs` >>
  gvs[ptr_owner_erases_def] >> metis_tac[]
QED

Theorem window_history_no_step:
  ptr_history_content tn s t ==>
  ptr_history_content (tn with t_var := tv)
    (s with <| vs_inst_idx := si; vs_gas_readings := rs |>)
    (t with <| vs_inst_idx := ti; vs_gas_readings := rs |>)
Proof
  simp[ptr_history_content_tvar, ptr_history_content_def, ptr_taint_content_def,
       ptr_taint_control_def, ptr_core_shared_def, ptr_shared_fields_def,
       contract_storage_def, contract_transient_def] >> strip_tac >> gvs[]
QED

Triviality window_start_with_readings:
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME c /\ MEM c.inst_opcode [CREATE; CREATE2] ==>
  create_window cont f pg (s with vs_gas_readings := rs) G tn
    (set c.inst_outputs) (read_effects c.inst_opcode) (window_write_effects c.inst_opcode)
    (DRESTRICT G (COMPL (set c.inst_outputs)))
    (tn with t_var := DRESTRICT tn.t_var (COMPL (set c.inst_outputs)))
    (s with <| vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := rs |>)
Proof
  mp_tac (Q.SPECL [`cont`, `f`, `pg`, `s with vs_gas_readings := rs`, `G`, `tn`, `bb`, `c`]
    (CONJUNCT1 create_window_rules)) >> simp[]
QED

Theorem window_create_paired_start:
  ptr_paired_sample positions a at (tokens,registry,births,PT,TG,saved,entries) /\
  ptr_ledger_erases dyn births TG a.po_prov /\
  a.po_inst = at.po_inst /\ MEM a.po_inst.inst_opcode [CREATE; CREATE2] /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  get_instruction bb a.po_state.vs_inst_idx = SOME a.po_inst /\
  lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bt /\
  get_instruction bt at.po_state.vs_inst_idx = SOME at.po_inst /\
  hidden = set a.po_inst.inst_outputs /\
  reads = read_effects a.po_inst.inst_opcode /\
  writes = window_write_effects a.po_inst.inst_opcode /\
  G = DRESTRICT a.po_prov (COMPL hidden) /\
  gt = DRESTRICT at.po_prov (COMPL hidden) /\
  tn = (a.po_taint with t_var := DRESTRICT a.po_taint.t_var (COMPL hidden)) /\
  tt = (at.po_taint with t_var := DRESTRICT at.po_taint.t_var (COMPL hidden)) /\
  s0 = (a.po_state with vs_gas_readings := rs) /\
  t0 = (at.po_state with vs_gas_readings := rs) /\
  s = (s0 with vs_inst_idx := SUC s0.vs_inst_idx) /\
  t = (t0 with vs_inst_idx := SUC t0.vs_inst_idx) ==>
  (create_window cont a.po_fn a.po_params s0 a.po_prov a.po_taint hidden reads writes G tn s /\
    create_window cont at.po_fn at.po_params t0 at.po_prov at.po_taint hidden reads writes gt tt t /\
    window_paired_values births positions hidden (DRESTRICT TG (COMPL hidden)) tn
      a.po_fn at.po_fn s t /\
    ptr_ledger_erases dyn births (DRESTRICT TG (COMPL hidden)) G /\
    ptr_history_content tn s t)
Proof
  simp[ptr_paired_sample_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `a.po_inst = at.po_inst` SUBST_ALL_TAC >>
  rpt conj_tac
  >- (mp_tac (Q.INST [`s` |-> `a.po_state`, `bb` |-> `bb`, `c` |-> `at.po_inst`,
        `f` |-> `a.po_fn`, `pg` |-> `a.po_params`, `G` |-> `a.po_prov`,
        `tn` |-> `a.po_taint`] (SPEC_ALL window_start_with_readings)) >> simp[])
  >- (mp_tac (Q.INST [`s` |-> `at.po_state`, `bb` |-> `bt`, `c` |-> `at.po_inst`,
        `f` |-> `at.po_fn`, `pg` |-> `at.po_params`, `G` |-> `at.po_prov`,
        `tn` |-> `at.po_taint`] (SPEC_ALL window_start_with_readings)) >> simp[])
  >- (mp_tac (Q.INST [`s` |-> `a.po_state with vs_gas_readings := rs`,
        `t` |-> `at.po_state with vs_gas_readings := rs`,
        `hidden` |-> `{}:string set`, `outputs` |-> `set at.po_inst.inst_outputs`,
        `TG` |-> `TG`, `tn` |-> `a.po_taint`, `f` |-> `a.po_fn`, `g` |-> `at.po_fn`,
        `si` |-> `SUC a.po_state.vs_inst_idx`, `ti` |-> `SUC at.po_state.vs_inst_idx`]
        (INST_TYPE [alpha |-> ``:num``, beta |-> ``:num``] (SPEC_ALL window_paired_values_hide))) >>
      simp[window_paired_values_all] >>
      impl_tac >- (irule ptr_mixed_vars_fields >> qexistsl_tac [`a.po_state`, `at.po_state`, `a.po_taint`] >> simp[]) >>
      simp[])
  >- (irule window_ledger_hide >> simp[])
  >- (mp_tac (Q.INST [`s` |-> `a.po_state`, `t` |-> `at.po_state`]
        (SPEC_ALL window_history_no_step)) >> simp[])
QED

Theorem window_skip_from_consulted:
  (!v. v IN vars /\ v IN sv ==> v IN tv) /\
  (!e. e IN reads_or_writes /\ e IN sw ==> e IN tw) /\
  (!e. e IN writes /\ e IN sr ==> e IN tr) /\
  ((skip : string set -> effect set -> effect set -> instruction -> bool) sv sr sw src <=>
    ~DISJOINT sv vars \/ ~DISJOINT sw reads_or_writes \/ ~DISJOINT sr writes) /\
  (skip tv tr tw dst <=>
    ~DISJOINT tv vars \/ ~DISJOINT tw reads_or_writes \/ ~DISJOINT tr writes) /\
  ~skip tv tr tw dst ==> ~skip sv sr sw src
Proof
  simp[DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

Theorem window_draft_skip_from_consulted:
  (!v. MEM v (inst_uses i) /\ v IN sv ==> v IN tv) /\
  (!e. (e IN read_effects i.inst_opcode \/ e IN window_write_effects i.inst_opcode) /\
       e IN sw ==> e IN tw) /\
  (!e. e IN window_write_effects i.inst_opcode /\ e IN sr ==> e IN tr) /\
  ~window_dependent tv tr tw i ==> ~window_dependent sv sr sw i
Proof
  strip_tac >>
  irule (Q.INST [`skip` |-> `window_dependent`] (SPEC_ALL window_skip_from_consulted)) >>
  qexistsl_tac [`i`,`read_effects i.inst_opcode UNION window_write_effects i.inst_opcode`,
    `tr`,`tv`,`tw`,`set (inst_uses i)`,`window_write_effects i.inst_opcode`] >>
  fs[window_dependent_def] >> metis_tac[]
QED

Theorem window_alloca_assignment_footprint:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\ i.inst_outputs = [out] /\
  FLOOKUP lp (Allocation i.inst_id) = SOME p /\
  j = concretize_inst_with_positions lp i ==>
    j.inst_outputs = i.inst_outputs /\ inst_uses j = inst_uses i /\
    read_effects j.inst_opcode = read_effects i.inst_opcode /\
    window_write_effects j.inst_opcode = window_write_effects i.inst_opcode /\
    !tv tr tw. ~window_dependent tv tr tw i /\ ~window_dependent tv tr tw j
Proof
  simp[concretize_inst_with_positions_def, passSharedDefsTheory.mk_assign_inst_def,
       inst_uses_def, operand_vars_def, operand_var_def, window_dependent_def,
       window_write_effects_def, read_effects_def, write_effects_def, empty_effects_def]
QED

Theorem window_direct_alloca_load_liveset:
  wf_function f /\ all_reachable f /\ ssa_form f /\
  EVERY inst_wf (fn_insts f) /\ fn_ptr_ok P f /\
  MEM alloc (fn_insts f) /\ alloc.inst_opcode = ALLOCA /\
  alloc.inst_outputs = [v] /\
  active_inst f load s /\ load.inst_opcode = MLOAD /\ load.inst_operands = [Var v] ==>
  ?uses. FLOOKUP (context_mem_livesets (concretize_memloc_fuel f) ctx f
    (bp_analyze_fuel (concretize_memloc_fuel f) (cfg_analyze f) f)
    (cfg_analyze f)) (Allocation alloc.inst_id) = SOME uses /\
    MEM (s.vs_current_bb,s.vs_inst_idx) uses
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `v IN ptr_bp_alloc_roots f alloc.inst_id` by
    (simp[ptr_bp_alloc_roots_def, inst_output_def] >> qexists_tac `alloc` >> simp[]) >>
  `v IN pointer_derived_vars f (ptr_bp_alloc_roots f alloc.inst_id)` by
    metis_tac[pointer_derived_vars_roots, ptr_bp_alloc_roots_finite, SUBSET_DEF] >>
  qabbrev_tac `bp = bp_analyze_fuel (concretize_memloc_fuel f) (cfg_analyze f) f` >>
  `?off. MEM (Ptr (Allocation alloc.inst_id) off) (bp_get_ptrs bp v)` by
    (simp[Abbr `bp`] >> irule ptr_bp_production_coverage >>
     simp[bp_scan_production_complete] >> metis_tac[]) >>
  `MEM (Allocation alloc.inst_id) (find_base_allocas bp (Var v))` by
    (simp[GSYM bp_bases_find_base_allocas, concretizeAnalysisBoundaryTheory.bp_bases_def,
          MEM_MAP] >>
     qexists_tac `Ptr (Allocation alloc.inst_id) off` >> simp[ptr_base_def]) >>
  irule concretize_active_local_liveset >>
  simp[] >> qexists_tac `load` >>
  fs[Abbr `bp`, ml_read_gen_def, inst_read_op_def, mem_read_ops_def,
     find_base_allocas_opt_def, ml_used_gen_def, ml_operand_gen_def]
QED

Theorem window_direct_alloca_load_bound:
  output = (apply_context_concretize_layout ctx layout f) with
    fn_bb_eom := concretize_entry_block_ends (concretize_memloc_fuel f)
      ctx reserved layout f /\
  MEM output CT.ctx_functions /\ ptr_stage_placements CT positions /\
  static_alloca_items f = SOME items /\
  wf_function f /\ all_reachable f /\ ssa_form f /\
  EVERY inst_wf (fn_insts f) /\ fn_ptr_ok P f /\
  MEM alloc (fn_insts f) /\ alloc.inst_opcode = ALLOCA /\
  alloc.inst_outputs = [v] /\ alloc.inst_operands = [Lit sz] /\
  active_inst f load s /\ load.inst_opcode = MLOAD /\ load.inst_operands = [Var v] ==>
  ?p bound. FLOOKUP positions (Allocation alloc.inst_id) = SOME (p,w2n sz) /\
    FLOOKUP output.fn_bb_eom s.vs_current_bb = SOME bound /\ p + w2n sz <= bound
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM (Allocation alloc.inst_id,w2n sz) items` by
    (drule_all static_alloca_items_ALLOCA_exact >> strip_tac >>
     drule static_alloca_items_MEM >>
     disch_then (qspec_then `(Allocation alloc.inst_id,w2n sz)` mp_tac) >>
     gvs[] >> metis_tac[]) >>
  drule_all ptr_layout_own_mems >>
  disch_then (qspecl_then [`layout`, `ctx`] assume_tac) >>
  `FLOOKUP positions (Allocation alloc.inst_id) =
      SOME (THE (FLOOKUP layout.cl_positions (Allocation alloc.inst_id)),w2n sz)` by
    (fs[concretizePtrStagePlacementsTheory.ptr_stage_placements_def] >>
     qexists_tac `output` >> gvs[]) >>
  drule_all window_direct_alloca_load_liveset >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  qpat_x_assum `active_inst _ _ _`
    (qx_choose_then `bb` strip_assume_tac o REWRITE_RULE[active_inst_def]) >>
  `MEM (bb.bb_label,s.vs_inst_idx) uses` by gvs[] >>
  drule_all concretize_local_live_block_end >>
  disch_then (qspecl_then [`reserved`, `layout`] strip_assume_tac) >>
  qexistsl_tac [`THE (FLOOKUP layout.cl_positions (Allocation alloc.inst_id))`, `bound`] >>
  gvs[]
QED

Theorem window_skip_pair:
  create_window cont f pg s0 G0 tn0 hidden reads writes G tn s /\
  create_window cont g pt t0 Gt0 tt0 hidden reads writes gt tt t /\
  cont G tn f s /\ cont gt tt g t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME x /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME bt /\
  get_instruction bt t.vs_inst_idx = SOME x /\
  ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
  window_dependent hidden reads writes x /\ x.inst_outputs <> [] /\
  window_paired_values births positions hidden TG tn f g s t /\
  ptr_ledger_erases dyn births TG G /\
  ptr_history_content tn s t /\
  outputs = set x.inst_outputs /\
  hidden' = hidden UNION outputs /\
  reads' = reads UNION read_effects x.inst_opcode /\
  writes' = writes UNION window_write_effects x.inst_opcode /\
  G' = DRESTRICT G (COMPL outputs) /\ gt' = DRESTRICT gt (COMPL outputs) /\
  tn' = (tn with t_var := DRESTRICT tn.t_var (COMPL outputs)) /\
  tt' = (tt with t_var := DRESTRICT tt.t_var (COMPL outputs)) /\
  s' = (s with vs_inst_idx := SUC s.vs_inst_idx) /\
  t' = (t with vs_inst_idx := SUC t.vs_inst_idx) ==>
  create_window cont f pg s0 G0 tn0 hidden' reads' writes' G' tn' s' /\
  create_window cont g pt t0 Gt0 tt0 hidden' reads' writes' gt' tt' t' /\
  window_paired_values births positions hidden' (DRESTRICT TG (COMPL outputs)) tn' f g s' t' /\
  ptr_ledger_erases dyn births (DRESTRICT TG (COMPL outputs)) G' /\
  ptr_history_content tn' s' t'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >> rpt conj_tac
  >- (mp_tac (Q.SPECL [`cont`,`f`,`pg`,`s0`,`G0`,`tn0`,`hidden`,`reads`,`writes`,
       `G`,`tn`,`s`,`bb`,`x`] (List.nth (CONJUNCTS create_window_rules,1))) >> simp[])
  >- (mp_tac (Q.SPECL [`cont`,`g`,`pt`,`t0`,`Gt0`,`tt0`,`hidden`,`reads`,`writes`,
       `gt`,`tt`,`t`,`bt`,`x`] (List.nth (CONJUNCTS create_window_rules,1))) >> simp[])
  >- (irule window_paired_values_hide >> simp[])
  >- (irule window_ledger_hide >> simp[])
QED

Theorem window_fresh_alloca_bytes:
  a.inst_opcode = ALLOCA /\ a.inst_operands = [Lit sz] /\
  FLOOKUP s.vs_allocas a.inst_id = NONE /\
  FLOOKUP s'.vs_allocas a.inst_id = SOME (b,w2n sz) ==>
  !j. j < w2n sz ==> b+j IN (step_taint a s s' tn).t_mem
Proof
  simp[step_taint_def, mem_taint_def, new_site_bytes_def, step_writes_def,
       source_memory_write_ranges_def, range_bytes_def, FLOOKUP_DEF] >>
  rpt strip_tac >> disj1_tac >> disj2_tac >> disj1_tac >>
  qexistsl_tac [`a.inst_id`, `b`, `w2n sz`] >> simp[]
QED

Theorem window_paired_jump_values:
  window_paired_values births positions hidden TG tn f g s t /\
  ptr_history_content tn s t ==>
  window_paired_values births positions hidden TG tn f g (jump_to l s) (jump_to l t) /\
  ptr_history_content tn (jump_to l s) (jump_to l t)
Proof
  simp[window_paired_values_def, ptr_mixed_vars_pointwise, window_visible_state_def,
       lookup_var_def, jump_to_def, ptr_history_content_def, ptr_taint_content_def,
       ptr_taint_control_def, ptr_core_shared_def, ptr_shared_fields_def,
       contract_storage_def, contract_transient_def] >> strip_tac >> gvs[]
QED

Theorem window_succ_without_phis:
  create_window cont f pg s0 G0 tn0 hidden reads writes G tn s /\
  cont G tn f s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME jmp /\ sole_successor jmp l /\
  lookup_block l f.fn_blocks = SOME dst /\ dst.bb_instructions = i::rest /\
  i.inst_opcode <> PHI ==>
  create_window cont f pg s0 G0 tn0 hidden reads writes G tn (jump_to l s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`cont`,`f`,`pg`,`s0`,`G0`,`tn0`,`hidden`,`reads`,`writes`,
        `G`,`tn`,`s`,`bb`,`jmp`,`l`,`dst`,`jump_to l s`,`{}`,`tn`]
    (List.nth (CONJUNCTS create_window_rules,3))) >>
  simp[window_eval_phis_def, window_phi_skipped_def, phi_outputs_def, phi_prefix_length_def,
       entry_prov_def, entry_taint_vars_def, phis_prov_def, phis_taint_def,
       jump_to_def, DRESTRICT_UNIV, taint_component_equality]
QED

Theorem window_paired_fresh_alloca_values:
  a.inst_opcode = ALLOCA /\ a.inst_operands = [Lit sz] /\ a.inst_outputs = [out] /\
  ~retpc_var f out /\
  FLOOKUP lp (Allocation a.inst_id) = SOME p /\
  FLOOKUP positions (Allocation a.inst_id) = SOME (p,w2n sz) /\
  FLOOKUP s.vs_allocas a.inst_id = NONE /\ FLOOKUP births (token,a.inst_id) = NONE /\
  window_paired_values births positions hidden TG tn f g s t ==>
  ?s' t'. step_inst_base a s = OK s' /\
    step_inst_base (concretize_inst_with_positions lp a) t = OK t' /\
    FLOOKUP s'.vs_allocas a.inst_id = SOME (s.vs_alloca_next,w2n sz) /\
    window_paired_values (births |+ ((token,a.inst_id),(s.vs_alloca_next,w2n sz)))
      positions (hidden DIFF {out}) (ptr_tagged_step token PT TG a s')
      (step_taint a s s' tn) f g s' t'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `s' = update_var out (n2w s.vs_alloca_next)
    (s with <|vs_allocas := s.vs_allocas |+ (a.inst_id,(s.vs_alloca_next,w2n sz));
               vs_alloca_next := s.vs_alloca_next + w2n sz|>)` >>
  qabbrev_tac `t' = update_var out (n2w p) t` >>
  qexistsl_tac [`s'`, `t'`] >>
  simp[Abbr `t'`, Abbr `s'`, step_inst_base_def, exec_alloca_def, eval_operand_def,
       concretize_inst_with_positions_def, passSharedDefsTheory.mk_assign_inst_def,
       update_var_def, FLOOKUP_UPDATE] >>
  simp[window_paired_values_def, ptr_mixed_vars_pointwise, window_visible_state_def,
       lookup_var_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
  qpat_x_assum `window_paired_values _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[window_paired_values_def, ptr_mixed_vars_pointwise, window_visible_state_def,
       lookup_var_def, FLOOKUP_DRESTRICT] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qx_gen_tac `v` >>
  qpat_x_assum `!x. if _ then _ else _` (qspec_then `v` mp_tac) >>
  `~retpc_var g out` by fs[] >>
  `ptr_value_transport (births |+ ((token,a.inst_id),(s.vs_alloca_next,w2n sz)))
      positions (SOME (token,a.inst_id)) {} (n2w s.vs_alloca_next) (n2w p)` by
    simp[ptr_value_transport_def, FLOOKUP_UPDATE, WORD_SUB_REFL, WORD_ADD_0] >>
  Cases_on `v = out` >> Cases_on `v IN hidden` >>
  simp[ptr_tagged_step_def, step_taint_def, out_taint_def, set_prov_def,
       eval_operand_def, FLOOKUP_UPDATE, op_taint_def, set_var_taint_def] >>
  gvs[WORD_SUB_REFL, WORD_ADD_0, ptr_lookup_transport_def] >>
  Cases_on `retpc_var g v` >> simp[] >>
  Cases_on `FLOOKUP s.vs_vars v` >> Cases_on `FLOOKUP t.vs_vars v` >> simp[] >>
  strip_tac >> irule ptr_value_transport_birth_extension >>
  goal_assum (drule_at Any) >> simp[FLOOKUP_UPDATE] >> rpt gen_tac >>
  Cases_on `owner = (token,a.inst_id)` >> gvs[]
QED

Theorem window_seed_provenance:
  ptr_paired_prefix R lp positions lo v0 C CT h a ht at done tokens registry
     births PT TG saved entries H calls ws /\
  ptr_discipline lo C v0 /\ EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions ==>
  ptr_ledger_erases (dyn_floor C v0) births TG a.po_prov /\
  !aid. FLOOKUP births (HD tokens,aid) = FLOOKUP a.po_state.vs_allocas aid
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule ptr_paired_prefix_memory >> strip_tac >>
  drule ptr_paired_memory_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_ownership >> strip_tac >>
  conj_tac
  >- (drule_all ptr_source_ownership_prov_erases >> simp[])
  >- (drule ptr_source_ownership_caches >> strip_tac >>
      drule ptr_source_birth_caches_active_lookup >> simp[])
QED

Theorem window_draft_reads_all:
  !cont f pg s0 G0 tn0 hidden reads writes G tn s.
  create_window cont f pg s0 G0 tn0 hidden reads writes G tn s ==>
  reads = all_effects
Proof
  ho_match_mp_tac create_window_ind >> rw[read_effects_def] >>
  fs[read_effects_def, all_effects_def, EXTENSION] >> Cases >> simp[]
QED

Theorem window_draft_steps_no_writes:
  create_window cont f pg s0 G0 tn0 hidden reads writes G tn s /\
  ~window_dependent hidden reads writes i ==>
  window_write_effects i.inst_opcode = {}
Proof
  strip_tac >> drule window_draft_reads_all >> strip_tac >>
  `all_effects = UNIV` by (simp[all_effects_def, EXTENSION] >> Cases >> simp[]) >>
  fs[window_dependent_def, DISJOINT_DEF]
QED

Theorem window_fresh_alloca_ghosts:
  a.inst_opcode = ALLOCA /\ a.inst_operands = [Lit sz] /\ a.inst_outputs = [v] /\
  j = concretize_inst_with_positions lp a /\
  FLOOKUP lp (Allocation a.inst_id) = SOME p /\
  FLOOKUP s.vs_allocas a.inst_id = NONE /\
  FLOOKUP births (token,a.inst_id) = NONE /\
  ptr_history_content tn s t /\ ptr_ledger_erases dyn births TG G /\
  step_inst_base a s = OK s' /\ step_inst_base j t = OK t' ==>
  FLOOKUP (step_prov PG G a s') v = SOME (s.vs_alloca_next,w2n sz) /\
  FLOOKUP (ptr_tagged_step token PT TG a s') v = SOME (token,a.inst_id) /\
  FLOOKUP (step_prov Pt gt j t') v = NONE /\
  op_taint (step_taint j t t' tt) (Var v) = {} /\
  ptr_history_content (step_taint a s s' tn) s' t' /\
  ptr_ledger_erases dyn (births |+ ((token,a.inst_id),(s.vs_alloca_next,w2n sz)))
    (ptr_tagged_step token PT TG a s') (step_prov PG G a s')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  gvs[step_inst_base_def, exec_alloca_def, concretize_inst_with_positions_def,
      passSharedDefsTheory.mk_assign_inst_def, LET_THM, eval_operand_def] >>
  simp[step_prov_def, out_prov_def, first_prov_def, op_prov_def, ptr_tagged_step_def, set_prov_def,
       FLOOKUP_UPDATE, step_taint_def, eval_operand_def, out_taint_def, op_taint_def, set_var_taint_def,
       update_var_def, FLOOKUP_DRESTRICT, ptr_ledger_erases_def] >>
  rpt conj_tac
  >- (qpat_x_assum `ptr_history_content _ _ _` mp_tac >>
      simp[ptr_history_content_def, ptr_taint_content_def, ptr_taint_control_def,
           ptr_core_shared_def, ptr_shared_fields_def, contract_storage_def, contract_transient_def,
           imm_taint_def, store_taint_def, adopt_reset_def] >> strip_tac >> gvs[])
  >- (qx_gen_tac `name` >> Cases_on `v = name` >> simp[ptr_owner_erases_def, FLOOKUP_UPDATE] >>
      qpat_x_assum `ptr_ledger_erases _ _ _ _` mp_tac >>
      simp[ptr_ledger_erases_def] >> strip_tac >>
      qpat_x_assum `!v. ptr_owner_erases _ _ _ _` (qspec_then `name` mp_tac) >>
      Cases_on `FLOOKUP TG name` >> simp[ptr_owner_erases_def, FLOOKUP_UPDATE] >>
      Cases_on `x = (token,a.inst_id)` >> gvs[FLOOKUP_DEF] >> metis_tac[])
  >- (fs[ptr_ledger_erases_def] >> rpt strip_tac >> Cases_on `v = v'` >> gvs[] >> metis_tac[])
QED

Theorem window_alloca_jump_load_local:
  a.inst_opcode = ALLOCA /\ a.inst_operands = [Lit sz] /\ a.inst_outputs = [v] /\
  j = concretize_inst_with_positions lp a /\
  FLOOKUP lp (Allocation a.inst_id) = SOME p /\
  FLOOKUP s.vs_allocas a.inst_id = NONE /\
  FLOOKUP births (token,a.inst_id) = NONE /\
  ptr_history_content tn s t /\ ptr_ledger_erases dyn births TG G /\
  step_inst_base a s = OK s' /\ step_inst_base j t = OK t' /\
  i.inst_opcode = MLOAD /\ i.inst_operands = [Var v] /\
  32 <= w2n sz /\ p + w2n sz <= bound /\ p + w2n sz < dimword(:256) /\
  w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  static_mem_ok bound CT g i (jump_to l t') /\
  ptr_state_ok bound (step_prov Pt gt j t') (step_taint j t t' tt) g i (jump_to l t')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all window_fresh_alloca_ghosts >>
  disch_then (qspecl_then [`tt`,`gt`,`Pt`,`PT`,`PG`] strip_assume_tac) >>
  `w2n (n2w p:bytes32) = p` by (simp[w2n_n2w] >> irule LESS_MOD >> decide_tac) >>
  `eval_operand (Var v) (jump_to l t') = SOME (n2w p)` by
    (qpat_x_assum `step_inst_base j t = OK t'` mp_tac >>
     simp[concretize_inst_with_positions_def, passSharedDefsTheory.mk_assign_inst_def,
          step_inst_base_def, eval_operand_def, lookup_var_def, jump_to_def,
          update_var_def, FLOOKUP_UPDATE] >> strip_tac >> gvs[FLOOKUP_UPDATE]) >>
  `w2n (jump_to l t').vs_initial_fmp <= w2n (jump_to l t').vs_fmp` by
    (qpat_assum `ptr_history_content tn s t` (mp_tac o MATCH_MP ptr_history_content_control) >>
     qpat_x_assum `step_inst_base j t = OK t'` mp_tac >>
     simp[concretize_inst_with_positions_def, passSharedDefsTheory.mk_assign_inst_def,
          step_inst_base_def, eval_operand_def, update_var_def, jump_to_def,
          ptr_taint_control_def, ptr_core_shared_def, ptr_shared_fields_def] >> rpt strip_tac >> gvs[]) >>
  irule window_mload_target_point >> simp[] >>
  qexistsl_tac [`p`,`w2n sz`] >> gvs[]
QED

Theorem window_alloca_step:
  create_window cont f pg s0 G0 tn0 hidden reads writes G tn s /\
  cont G tn f s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  a.inst_opcode = ALLOCA /\ a.inst_operands = [Lit sz] /\ a.inst_outputs = [out] /\
  FLOOKUP lp (Allocation a.inst_id) = SOME p /\
  (i = a \/ i = concretize_inst_with_positions lp a) /\
  step_inst_base i s = OK s' ==>
  create_window cont f pg s0 G0 tn0 (hidden DIFF {out}) reads writes
    (step_prov pg G i s') (step_taint i s s' tn)
    (s' with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`cont`,`f`,`pg`,`s0`,`G0`,`tn0`,`hidden`,`reads`,`writes`,
    `G`,`tn`,`s`,`bb`,`i`,`s'`] (List.nth (CONJUNCTS create_window_rules,2))) >>
  Cases_on `i = a` >> gvs[] >>
  simp[concretize_inst_with_positions_def, passSharedDefsTheory.mk_assign_inst_def,
       window_dependent_def, window_write_effects_def, is_terminator_def, is_pseudo_def,
       inst_uses_def, operand_vars_def, operand_var_def, read_effects_def, write_effects_def,
       empty_effects_def]
QED

Theorem window_hidden_values_can_disagree:
  window_paired_values births positions hidden TG tn f g s t /\
  v IN hidden /\ ~retpc_var f v /\ FLOOKUP TG v = NONE /\
  op_taint tn (Var v) = {} /\ x <> y ==>
  window_paired_values births positions hidden TG tn f g (update_var v x s) (update_var v y t) /\
  ~ptr_mixed_vars births positions TG tn f g (update_var v x s) (update_var v y t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
  >- fs[window_paired_values_def, window_visible_state_def, update_var_def] >>
  strip_tac >> drule_all ptr_mixed_vars_lookup >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE,
       ptr_lookup_transport_def, ptr_value_transport_scalar_empty]
QED
