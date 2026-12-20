Theory loadElimSingletonCurrentness
Ancestors
  loadElimSingletonSuffix loadElimConfiguredGeneration loadElimGenerationSound
  loadElimRetainedStore loadElimNoWriteRead loadElimOccurrenceRead
  loadElimTransferRetention loadElimKeyShapeInvariant loadElimKeyRead
  loadElimKeyReadOperational
  loadElimSolverProvenance loadElimActualGeneration loadElimOccurrence
  dfAnalyzeDefs cfgDefs rich_list venomExecProofs venomExecProps
  loadElimDefs loadElimTransferProvenance dfgCorrectnessProof loadElimOperandValidity
  venomExecSemantics venomState venomEffects venomInst
  finite_map list pred_set words passSharedProps passSharedDefs venomWf venomMemDefs
  memLocDefs arithmetic codegenRel

Theorem le_mutable_no_write_read:
  MEM (space,eff) [(AddrSp_Memory,Eff_MEMORY);
    (AddrSp_Storage,Eff_STORAGE); (AddrSp_Transient,Eff_TRANSIENT)] /\
  step_inst fuel C inst s = OK t /\
  eff NOTIN write_effects inst.inst_opcode ==>
  le_read_address space a t = le_read_address space a s
Proof
  simp[] >> strip_tac >> gvs[]
  >- (drule_all le_memory_read_no_write_step >> simp[])
  >- (drule_all le_storage_read_no_write_step >> simp[]) >>
  drule_all le_transient_read_no_write_step >> simp[]
QED

Theorem le_configured_mutable_store_exists:
  le_configured_context ctx /\
  MEM ctx.lctx_addr_space [AddrSp_Memory;AddrSp_Storage;AddrSp_Transient] ==>
  ?st. ctx.lctx_config.lc_store = SOME st
Proof
  simp[le_configured_context_def] >> strip_tac >>
  gvs[memory_config_def, storage_config_def, transient_config_def,
      dload_config_def, calldataload_config_def]
QED

Theorem le_configured_load_no_mutable_write:
  le_configured_context ctx /\ inst.inst_opcode = ctx.lctx_config.lc_load /\
  MEM (ctx.lctx_addr_space,eff) [(AddrSp_Memory,Eff_MEMORY);
    (AddrSp_Storage,Eff_STORAGE); (AddrSp_Transient,Eff_TRANSIENT)] ==>
  eff NOTIN write_effects inst.inst_opcode
Proof
  strip_tac >> drule_all le_configured_load_opcode >>
  simp[] >> strip_tac >> gvs[write_effects_def, empty_effects_def]
QED

Theorem le_configured_retained_step_keeps:
  inst = EL n bb.bb_instructions /\
  le_configured_context ctx /\ inst_wf inst /\ wf_alias_sets ctx.lctx_aliases /\
  FLOOKUP (unwrap_load_lattice (load_transfer ctx inst initial)) key = SOME ops /\
  (!op. ops = [op] ==> ~le_transfer_generates ctx inst key op) /\
  space = ctx.lctx_addr_space /\
  rd = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp space key /\
  (!wk off len.
    (ctx.lctx_config.lc_store = SOME inst.inst_opcode /\
     wk = load_get_write_key ctx.lctx_dfg ctx.lctx_bp space
            (normalize_operand ctx.lctx_dfg []) inst \/
     space = AddrSp_Memory /\ (is_copy_opcode inst.inst_opcode \/ inst.inst_opcode = EXTCODECOPY) /\
     wk = LK_Loc (bp_get_write_location ctx.lctx_dfg ctx.lctx_bp inst AddrSp_Memory)) /\
    key IN FDOM (load_invalidate ctx.lctx_dfg ctx.lctx_aliases ctx.lctx_bp space
                    (unwrap_load_lattice initial) wk) /\
    MEM (off,len) (le_space_write_ranges space inst s) /\ len <> 0 ==>
    ?wr. wr = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp space wk /\
      le_location_range sites rd a (addr_space_word_scale space) /\
      le_location_range sites wr off len /\
      (!aid bid x z y w. rd.ml_alloca = SOME (Allocation aid) /\
        wr.ml_alloca = SOME (Allocation bid) /\ aid <> bid /\
        sites aid = SOME (x,z) /\ sites bid = SOME (y,w) ==>
        regions_disjoint (x,z) (y,w))) ==>
  le_occ_keeps space a (StepOcc bb n fuel s t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!eff. effect_of_addr_space space = SOME eff ==>
     MEM (space,eff) [(AddrSp_Memory,Eff_MEMORY);
       (AddrSp_Storage,Eff_STORAGE); (AddrSp_Transient,Eff_TRANSIENT)]` by
    (rpt strip_tac >> fs[le_configured_context_def] >>
     gvs[memory_config_def, storage_config_def, transient_config_def,
         dload_config_def, calldataload_config_def, effect_of_addr_space_def]) >>
  rewrite_tac[le_occ_keeps_def, GSYM (ASSUME ``inst = EL n bb.bb_instructions``)] >>
  gen_tac >> strip_tac >>
  `MEM (space,eff) [(AddrSp_Memory,Eff_MEMORY);
       (AddrSp_Storage,Eff_STORAGE); (AddrSp_Transient,Eff_TRANSIENT)]` by metis_tac[] >>
  `MEM ctx.lctx_addr_space [AddrSp_Memory;AddrSp_Storage;AddrSp_Transient]` by
    gvs[] >>
  `eff IN write_effects inst.inst_opcode` by first_assum ACCEPT_TAC >>
  sg `?wk. (ctx.lctx_config.lc_store = SOME inst.inst_opcode /\
          wk = load_get_write_key ctx.lctx_dfg ctx.lctx_bp space
                 (normalize_operand ctx.lctx_dfg []) inst \/
          space = AddrSp_Memory /\ (is_copy_opcode inst.inst_opcode \/ inst.inst_opcode = EXTCODECOPY) /\
          wk = LK_Loc (bp_get_write_location ctx.lctx_dfg ctx.lctx_bp inst AddrSp_Memory)) /\
        key IN FDOM (load_invalidate ctx.lctx_dfg ctx.lctx_aliases ctx.lctx_bp space
                     (unwrap_load_lattice initial) wk) /\ inst.inst_opcode <> INVOKE`
  >- suspend "invalidation" >>
  (conj_tac >- first_assum ACCEPT_TAC >>
   rpt strip_tac >> Cases_on `len = 0` >- simp[regions_disjoint_def] >>
   `?wr. wr = load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp space wk /\
     le_location_range sites rd a (addr_space_word_scale space) /\
     le_location_range sites wr off len /\
     (!aid bid x z y w. rd.ml_alloca = SOME (Allocation aid) /\
       wr.ml_alloca = SOME (Allocation bid) /\ aid <> bid /\
       sites aid = SOME (x,z) /\ sites bid = SOME (y,w) ==>
       regions_disjoint (x,z) (y,w))` by metis_tac[] >>
   `0 < addr_space_word_scale space` by (Cases_on `space` >> simp[addr_space_word_scale_def]) >>
   irule le_retained_key_ranges_disjoint >> metis_tac[])
QED

Resume le_configured_retained_step_keeps[invalidation]:
  qpat_x_assum `space = ctx.lctx_addr_space` SUBST_ALL_TAC >>
  Cases_on `inst.inst_opcode = ctx.lctx_config.lc_load`
  >- (drule_all le_configured_load_no_mutable_write >> simp[]) >>
  Cases_on `ctx.lctx_config.lc_store = SOME inst.inst_opcode`
  >- (drule_all le_configured_store_opcode >> strip_tac >>
      `inst.inst_opcode IN {MSTORE; MSTORE8; SSTORE; TSTORE}` by gvs[] >>
      drule_all inst_wf_store_shape >> strip_tac >>
      qexists_tac `load_get_write_key ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space
         (normalize_operand ctx.lctx_dfg []) inst` >>
      conj_tac >- simp[] >> conj_tac
      >- (irule le_retained_store_invalidation_member >>
          rpt conj_tac >| [first_assum ACCEPT_TAC, qexistsl [`op1`, `op2`] >> simp[],
            qexists_tac `ops` >> simp[], qexists_tac `inst.inst_opcode` >> simp[]]) >>
      gvs[]) >>
  drule_all le_configured_mutable_store_exists >> strip_tac >>
  `inst.inst_opcode <> st` by metis_tac[] >>
  drule_all le_retained_nonstore_effect >> strip_tac
  >- gvs[] >>
  qexists_tac `LK_Loc (bp_get_write_location ctx.lctx_dfg ctx.lctx_bp inst AddrSp_Memory)` >>
  gvs[FLOOKUP_DEF] >> spose_not_then assume_tac >> fs[is_copy_opcode_def]
QED

Finalise le_configured_retained_step_keeps

Theorem le_memory_invalidation_write_range:
  le_configured_context ctx /\ ctx.lctx_addr_space = AddrSp_Memory /\ inst_wf inst /\
  le_inst_operands_valid ctx.lctx_dfg inst s /\
  (ctx.lctx_config.lc_store = SOME inst.inst_opcode /\
   wk = load_get_write_key ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory
          (normalize_operand ctx.lctx_dfg []) inst \/
   (is_copy_opcode inst.inst_opcode \/ inst.inst_opcode = EXTCODECOPY) /\
   wk = LK_Loc (bp_get_write_location ctx.lctx_dfg ctx.lctx_bp inst AddrSp_Memory)) /\
  MEM (off,len) (source_memory_write_ranges inst s) /\ 0 < len /\
  (!ops w v aid delta.
    mem_write_ops inst = SOME ops /\ eval_operand ops.iao_ofst s = SOME w /\ off = w2n w /\
    (ops.iao_ofst = Var v \/ normalize_operand ctx.lctx_dfg [] ops.iao_ofst = Var v) /\
    bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
    ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v ==>
    ?b z. sites aid = SOME (b,z) /\ b <= off /\ off + len <= b + z /\
          (!d. delta = SOME d ==> off = b + d)) ==>
  le_location_range sites (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory wk) off len
Proof
  strip_tac
  >- (`MEM (off,len) (le_space_write_ranges ctx.lctx_addr_space inst s)` by
        simp[le_space_write_ranges_def] >>
      drule_all le_configured_store_write_generation >> strip_tac >>
      drule_all le_configured_store_opcode >> simp[] >> strip_tac >>
      `inst.inst_opcode IN {MSTORE; MSTORE8; SSTORE; TSTORE}` by gvs[] >>
      drule_all inst_wf_store_shape >> strip_tac >>
      qpat_x_assum `wk = _` SUBST_ALL_TAC >>
      qpat_assum `ctx.lctx_addr_space = _` (fn eq =>
        mp_tac (REWRITE_RULE [eq] (Q.INST [`w` |-> `n2w off`, `op` |-> `value`,
          `key` |-> `load_get_write_key ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory
            (normalize_operand ctx.lctx_dfg []) inst`] le_configured_generation_location_range))) >>
      simp[w2n_n2w, LESS_MOD] >>
      impl_tac
      >- (rpt conj_tac
          >- metis_tac[]
          >> rpt strip_tac >>
          qpat_x_assum `!ops w v aid delta. _`
            (qspecl_then [
              `<|iao_ofst := op1; iao_size := SOME (Lit 32w);
                 iao_max_size := SOME (Lit 32w)|>`,
              `n2w off`, `v`, `aid`, `delta`] mp_tac) >>
          gvs[mem_write_ops_def, w2n_n2w, LESS_MOD]) >>
      simp[]) >>
  mp_tac (Q.INST [`dfg` |-> `ctx.lctx_dfg`, `bp` |-> `ctx.lctx_bp`]
    le_copy_write_range_operands) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `wk = _` SUBST_ALL_TAC >>
  simp[load_key_to_memloc_def] >>
  qpat_x_assum `bp_get_write_location _ _ _ _ = _` (fn th => rewrite_tac[th]) >>
  (mp_tac (Q.INST [`sites` |-> `sites`, `dfg` |-> `ctx.lctx_dfg`, `bp` |-> `ctx.lctx_bp`,
      `ops` |-> `ops`, `s` |-> `s`, `w` |-> `x`, `len` |-> `len`] le_fixed_segment_runtime_word) >>
   impl_tac
   >- (simp[] >> conj_tac
       >- (rpt strip_tac >> gvs[eval_operand_def]) >>
       rpt strip_tac >>
       qpat_x_assum `!ops w v aid delta. _`
         (qspecl_then [`ops`, `x`, `v`, `aid`, `delta`] mp_tac) >>
       impl_tac >- gvs[] >> gvs[]) >>
   simp[])
QED

Theorem le_memory_invalidation_allocated_write:
  le_configured_context ctx /\ ctx.lctx_addr_space = AddrSp_Memory /\ inst_wf inst /\
  (ctx.lctx_config.lc_store = SOME inst.inst_opcode /\
   wk = load_get_write_key ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory
          (normalize_operand ctx.lctx_dfg []) inst \/
   (is_copy_opcode inst.inst_opcode \/ inst.inst_opcode = EXTCODECOPY) /\
   wk = LK_Loc (bp_get_write_location ctx.lctx_dfg ctx.lctx_bp inst AddrSp_Memory)) /\
  MEM (off,len) (source_memory_write_ranges inst s) /\
  (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory wk).ml_alloca =
    SOME (Allocation aid) ==>
  ?ops w v delta. mem_write_ops inst = SOME ops /\ eval_operand ops.iao_ofst s = SOME w /\
    off = w2n w /\
    (ops.iao_ofst = Var v \/ normalize_operand ctx.lctx_dfg [] ops.iao_ofst = Var v) /\
    bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
    ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `(_ /\ _) \/ (_ /\ _)` (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
  >- (`MEM (off,len) (le_space_write_ranges ctx.lctx_addr_space inst s)` by
        simp[le_space_write_ranges_def] >>
      drule_all le_configured_store_write_generation >> strip_tac >>
      drule_all le_configured_store_opcode >> strip_tac >>
      `inst.inst_opcode IN {MSTORE; MSTORE8; SSTORE; TSTORE}` by gvs[] >>
      drule_all inst_wf_store_shape >> strip_tac >>
      `(load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space wk).ml_alloca =
        SOME (Allocation aid)` by metis_tac[] >>
      `le_transfer_generates ctx inst wk value` by metis_tac[] >>
      drule_all le_configured_generation_allocated_address >>
      disch_then (qx_choosel_then [`v`, `delta`] strip_assume_tac) >>
      qexistsl [`<|iao_ofst := op1; iao_size := SOME (Lit 32w);
          iao_max_size := SOME (Lit 32w)|>`, `n2w off`, `v`, `delta`] >>
      gvs[mem_write_ops_def, w2n_n2w, LESS_MOD]) >>
  mp_tac (Q.INST [`dfg` |-> `ctx.lctx_dfg`, `bp` |-> `ctx.lctx_bp`]
    le_copy_write_range_operands) >>
  impl_tac >- simp[] >> strip_tac >>
  `(bp_segment_from_ops ctx.lctx_dfg ctx.lctx_bp ops).ml_alloca = SOME (Allocation aid)` by
    gvs[load_key_to_memloc_def] >>
  drule le_segment_root_operand >>
  disch_then (qx_choosel_then [`v`, `delta`] strip_assume_tac) >>
  qexistsl [`ops`, `x`, `v`, `delta`] >> simp[]
QED

(* Alternatives need not all denote the current read. Their multiplicity
   alone excludes a singleton overwrite at this retained step. *)
Theorem le_analyze_step_transfer:
  wf_function fn /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ n < LENGTH bb.bb_instructions ==>
  df_at NONE (load_analyze ctx fn) lbl (SUC n) =
  load_transfer ctx (EL n bb.bb_instructions)
    (df_at NONE (load_analyze ctx fn) lbl n)
Proof
  strip_tac >>
  `SUC n <= LENGTH bb.bb_instructions` by simp[] >>
  `n <= LENGTH bb.bb_instructions` by simp[] >>
  `df_at NONE (load_analyze ctx fn) lbl (SUC n) =
    FOLDL (\a i. load_transfer ctx i a)
      (df_at NONE (load_analyze ctx fn) lbl 0)
      (TAKE (SUC n) bb.bb_instructions)` by
    (irule le_analyze_prefix_fold >> simp[]) >>
  `df_at NONE (load_analyze ctx fn) lbl n =
    FOLDL (\a i. load_transfer ctx i a)
      (df_at NONE (load_analyze ctx fn) lbl 0)
      (TAKE n bb.bb_instructions)` by
    (irule le_analyze_prefix_fold >> simp[]) >>
  simp[TAKE_SUC, FOLDL_APPEND]
QED

Theorem le_occ_chain_fixed_read:
  !es u s. le_occ_chain u es s /\
  EVERY (\e. le_read_address space a (le_occ_after e) =
    le_read_address space a (le_occ_pre e)) es ==>
  le_read_address space a s = le_read_address space a u
Proof
  Induct >> simp[le_occ_chain_def] >> rpt strip_tac >> metis_tac[]
QED

Theorem le_occ_step_dfs:
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ MEM (StepOcc bb n fuel u t) es ==>
  MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre
Proof
  strip_tac >>
  `le_occ_valid C fn (StepOcc bb n fuel u t)` by
    metis_tac[le_occ_prefix_member] >>
  `?before. le_occ_prefix C fn s0 before (EL n bb.bb_instructions) u /\
    (!e. MEM e before ==> MEM e es)` by
    metis_tac[loadElimSingletonAvailabilityTheory.le_occ_prefix_step_before] >>
  `MEM u.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[le_occ_prefix_dfs] >>
  gvs[le_occ_valid_def] >> metis_tac[lookup_block_label]
QED

Theorem le_occ_step_wf:
  wf_function fn /\ fn_inst_wf fn /\ le_occ_valid C fn (StepOcc bb n fuel u t) ==>
  inst_wf (EL n bb.bb_instructions)
Proof
  simp[le_occ_valid_def] >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  fs[fn_inst_wf_def] >> metis_tac[EL_MEM]
QED

Theorem le_key_address_operand_injective:
  le_key_address space (LK_Op op) s = le_key_address space (LK_Op op) t ==>
  eval_operand op s = eval_operand op t
Proof
  simp[le_key_address_def] >>
  Cases_on `eval_operand op s` >> Cases_on `eval_operand op t` >> simp[w2n_11]
QED

(* Compatibility boundaries for callers carrying global DFG soundness. *)
