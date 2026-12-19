Theory loadElimKeyShapeInvariant
Ancestors
  loadElimDefs loadElimTransferProvenance loadElimAbsoluteKey
  loadElimLatticeSoundHelpers loadElimBilateralInvariant loadElimConvergence
  loadElimSolverHelpers loadElimKeyRead loadElimKeyReadOperational
  basePtrDefs cfgDefs venomWf venomInst finite_map list pred_set

Definition le_keys_satisfy_def:
  le_keys_satisfy Q ll <=>
    !k vs. FLOOKUP (unwrap_load_lattice ll) k = SOME vs ==> Q k
End

Definition le_configured_context_def:
  le_configured_context ctx <=>
    MEM (ctx.lctx_config,ctx.lctx_addr_space)
      [(memory_config,AddrSp_Memory); (storage_config,AddrSp_Storage);
       (transient_config,AddrSp_Transient); (dload_config,AddrSp_Data);
       (calldataload_config,AddrSp_Calldata)]
End

(* The wrapper caches BP and aliases, but may rebuild DFG at every round. *)
Theorem le_mk_load_context_projections[simp]:
  (mk_load_context bp aliases dfg config).lctx_bp = bp /\
  (mk_load_context bp aliases dfg config).lctx_aliases = aliases /\
  (mk_load_context bp aliases dfg config).lctx_dfg = dfg /\
  (mk_load_context bp aliases dfg config).lctx_config = config /\
  (mk_load_context bp aliases dfg config).lctx_addr_space = config_addr_space config
Proof
  simp[mk_load_context_def]
QED

Theorem le_mk_load_context_configured:
  MEM config [memory_config; transient_config; storage_config;
              dload_config; calldataload_config] ==>
  le_configured_context (mk_load_context bp aliases dfg config)
Proof
  simp[MEM] >> strip_tac >>
  gvs[le_configured_context_def, config_addr_space_def,
      memory_config_def, transient_config_def, storage_config_def,
      dload_config_def, calldataload_config_def]
QED

Theorem le_keys_satisfy_empty[simp]:
  le_keys_satisfy Q NONE /\ le_keys_satisfy Q (SOME FEMPTY)
Proof
  simp[le_keys_satisfy_def, unwrap_load_lattice_def]
QED

Theorem le_keys_satisfy_transfer:
  le_keys_satisfy Q ll /\
  (!k v. le_transfer_generates ctx inst k v ==> Q k) ==>
  le_keys_satisfy Q (load_transfer ctx inst ll)
Proof
  simp[le_keys_satisfy_def] >> rpt strip_tac
  >> drule le_transfer_lookup_origin >> metis_tac[]
QED

Theorem le_keys_satisfy_join:
  le_keys_satisfy Q a /\ le_keys_satisfy Q b ==>
  le_keys_satisfy Q (load_join a b)
Proof
  Cases_on `a` >> Cases_on `b`
  >> simp[le_keys_satisfy_def, load_join_def, unwrap_load_lattice_def]
  >> rpt strip_tac >> drule load_join_raw_lookup >> metis_tac[]
QED

Theorem le_keys_satisfy_fold:
  le_keys_satisfy Q ll /\
  (!inst k v. MEM inst insts /\ le_transfer_generates ctx inst k v ==> Q k) ==>
  le_keys_satisfy Q (FOLDL (\acc inst. load_transfer ctx inst acc) ll insts)
Proof
  qid_spec_tac `ll` >> Induct_on `insts` >> simp[]
  >> rpt strip_tac >> first_x_assum irule
  >> metis_tac[le_keys_satisfy_transfer]
QED

Theorem le_generated_key_absolute:
  le_configured_context ctx /\ (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_transfer_generates ctx inst k v ==>
  le_absolute_key ctx.lctx_addr_space k
Proof
  simp[le_configured_context_def, le_transfer_generates_def]
  >> rpt strip_tac >> gvs[]
  >> gvs[memory_config_def, storage_config_def, transient_config_def,
         dload_config_def, calldataload_config_def]
  >> metis_tac[SRULE [] le_empty_read_key_shape,
               SRULE [] le_empty_write_key_shape, le_dload_key_shape]
QED

Theorem le_absolute_keys_transfer:
  le_configured_context ctx /\ (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_keys_satisfy (le_absolute_key ctx.lctx_addr_space) ll ==>
  le_keys_satisfy (le_absolute_key ctx.lctx_addr_space) (load_transfer ctx inst ll)
Proof
  strip_tac >> irule le_keys_satisfy_transfer
  >> metis_tac[le_generated_key_absolute]
QED

Theorem le_absolute_keys_fold:
  le_configured_context ctx /\ (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_keys_satisfy (le_absolute_key ctx.lctx_addr_space) ll ==>
  le_keys_satisfy (le_absolute_key ctx.lctx_addr_space)
    (FOLDL (\acc inst. load_transfer ctx inst acc) ll insts)
Proof
  strip_tac >> irule le_keys_satisfy_fold
  >> metis_tac[le_generated_key_absolute]
QED

Theorem le_analyze_absolute_keys:
  wf_function fn /\ le_configured_context ctx /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) ==>
  (!lbl idx. le_keys_satisfy (le_absolute_key ctx.lctx_addr_space)
    (df_at NONE (load_analyze ctx fn) lbl idx)) /\
  (!lbl. le_keys_satisfy (le_absolute_key ctx.lctx_addr_space)
    (df_boundary NONE (load_analyze ctx fn) lbl))
Proof
  strip_tac >> irule le_df_analyze_invariant_bilateral >>
  simp[le_keys_satisfy_join, le_absolute_keys_transfer]
QED

Triviality le_generated_key_rooted:
  le_configured_context ctx /\ ssa_form fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  le_transfer_generates ctx inst k v ==>
  le_rooted_key ctx.lctx_addr_space k
Proof
  simp[le_configured_context_def, le_transfer_generates_def] >>
  rpt strip_tac >> gvs[] >>
  gvs[memory_config_def, storage_config_def, transient_config_def,
      dload_config_def, calldataload_config_def]
  >~ [`le_rooted_key AddrSp_Data _`] >-
    simp[load_get_read_key_def, use_memloc_for_read_def, le_rooted_key_def] >>
  metis_tac[SRULE [] le_configured_read_rooted_key,
            SRULE [] le_configured_write_rooted_key]
QED

Theorem le_rooted_keys_transfer:
  le_configured_context ctx /\ ssa_form fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  le_keys_satisfy (le_rooted_key ctx.lctx_addr_space) ll ==>
  le_keys_satisfy (le_rooted_key ctx.lctx_addr_space) (load_transfer ctx inst ll)
Proof
  strip_tac >> irule le_keys_satisfy_transfer >>
  metis_tac[le_generated_key_rooted]
QED

Theorem le_rooted_keys_fold:
  le_configured_context ctx /\ ssa_form fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  le_keys_satisfy (le_rooted_key ctx.lctx_addr_space) ll ==>
  le_keys_satisfy (le_rooted_key ctx.lctx_addr_space)
    (FOLDL (\acc inst. load_transfer ctx inst acc) ll insts)
Proof
  strip_tac >> irule le_keys_satisfy_fold >>
  metis_tac[le_generated_key_rooted]
QED

Theorem le_analyze_rooted_keys:
  wf_function fn /\ le_configured_context ctx /\ ssa_form fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn ==>
  (!lbl idx. le_keys_satisfy (le_rooted_key ctx.lctx_addr_space)
    (df_at NONE (load_analyze ctx fn) lbl idx)) /\
  (!lbl. le_keys_satisfy (le_rooted_key ctx.lctx_addr_space)
    (df_boundary NONE (load_analyze ctx fn) lbl))
Proof
  strip_tac >> irule le_df_analyze_invariant_bilateral >>
  simp[le_keys_satisfy_join] >> metis_tac[le_rooted_keys_transfer]
QED
