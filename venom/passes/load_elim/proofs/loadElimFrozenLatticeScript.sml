Theory loadElimFrozenLattice
Ancestors
  loadElimOccurrence loadElimKeyRead loadElimPaddedNoncall
  loadElimMemoryRel loadElimStructuralAvailability loadElimOccurrencePredecessor
  loadElimLatestRead loadElimBoundaryProvenance loadElimKeyShapeInvariant
  loadElimPhiCapture
  stateFrame venomExecProps venomState memLocDefs list finite_map pred_set

Definition le_key_address_at_def:
  (le_key_address_at site space (LK_Op op) s =
     OPTION_MAP w2n (eval_operand op s)) /\
  (le_key_address_at site space (LK_Loc ml) s =
     case (ml.ml_offset, ml.ml_size, ml.ml_alloca) of
       (SOME off, SOME sz, NONE) =>
         if sz = addr_space_word_scale space /\ off < dimword (:256)
         then SOME off else NONE
     | (SOME off, SOME sz, SOME (Allocation aid)) =>
         OPTION_BIND (site aid) (\p.
           let a = FST p + off in
           if sz = addr_space_word_scale space /\ a < dimword (:256)
           then SOME a else NONE)
     | _ => NONE)
End

Definition le_key_read_at_def:
  le_key_read_at site space key s =
    OPTION_BIND (le_key_address_at site space key s) (\a. le_read_address space a s)
End

Theorem le_key_read_at_allocas[simp]:
  le_key_read_at (FLOOKUP s.vs_allocas) space key s = le_key_read space key s
Proof
  `le_key_address_at (FLOOKUP s.vs_allocas) space key s = le_key_address space key s` by
    (Cases_on `key` >>
     simp[le_key_address_at_def, le_key_address_def, memloc_runtime_region_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >>
     gvs[AllCaseEqs(), arithmeticTheory.ADD_COMM]) >>
  simp[le_key_read_at_def, le_key_read_def] >>
  Cases_on `le_key_address space key s` >> simp[]
QED

Definition le_frozen_lattice_sound_def:
  le_frozen_lattice_sound C original fn sites space result s0 <=>
    (!h i s bb orig n key op.
      le_occ_prefix C fn s0 h i s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
      s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
      FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key =
        SOME [op] ==>
      ?w. le_key_read_at (sites h s) space key s = SOME w /\ eval_operand op s = SOME w) /\
    (!h i s bb orig n key vs pre join u p suffix.
      le_occ_prefix C fn s0 h i s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
      s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
      FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key =
        SOME vs /\ 1 < LENGTH vs /\
      h = pre ++ PhiOcc join u p :: suffix /\
      join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
      (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) ==>
      le_key_read_at (sites pre u) space key u = le_key_read_at (sites h s) space key s) /\
    (!h i s pre bb u p suffix pred key op.
      le_occ_prefix C fn s0 h i s /\
      h = pre ++ PhiOcc bb u p :: suffix /\ pre <> [] /\
      u.vs_prev_bb = SOME pred /\
      FLOOKUP (unwrap_load_lattice (df_boundary NONE result pred)) key =
        SOME [op] ==>
      ?w. le_key_read_at (sites pre u) space key u = SOME w /\ eval_operand op u = SOME w)
End

Theorem le_frozen_lattice_sound_initial:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb ==>
  le_frozen_lattice_sound C fn fn (\h s aid. FLOOKUP s.vs_allocas aid)
    ctx.lctx_addr_space (load_analyze ctx fn) s0
Proof
  strip_tac >>
  simp[le_frozen_lattice_sound_def, SF ETA_ss] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> gvs[SF ETA_ss] >>
  qpat_x_assum `wf_function fn` (fn wf =>
    assume_tac (MATCH_MP (Q.INST [`ctx` |-> `ctx`]
      le_analyze_accumulating_fixpoint) wf) >> assume_tac wf)
  >- (drule_all le_occ_prefix_singleton_current_structural >> strip_tac >>
      drule_all le_occ_prefix_singleton_available_structural >> simp[])
  >- (rename1 `join.bb_label = find_join_block (cfg_analyze fn) {} s.vs_current_bb` >>
      `find_join_block (cfg_analyze fn) {} s.vs_current_bb = join.bb_label` by simp[] >>
      `!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label` by metis_tac[] >>
      drule_all le_occ_latest_join_source_read >> simp[]) >>
  drule_all le_occ_prefix_phi_predecessor >> strip_tac >>
  `prev.bb_label = t.vs_current_bb` by metis_tac[lookup_block_label] >>
  `FLOOKUP (unwrap_load_lattice
      (df_boundary NONE (load_analyze ctx fn) t.vs_current_bb)) key = SOME [op]` by fs[] >>
  drule_all le_occ_prefix_exit_singleton_value_structural >> simp[]
QED

Theorem le_padded_exec_key_read:
  padded_exec_equiv G s t /\
  (!v. key = LK_Op (Var v) ==> v NOTIN G) ==>
  le_key_read space key t = le_key_read space key s
Proof
  strip_tac >> irule le_key_read_transport >> reverse conj_tac
  >- (Cases_on `key`
      >- (rename1 `le_key_address space (LK_Op op) t = _` >>
          `eval_operand op t = eval_operand op s` by
            (irule le_padded_operand_agreement >> fs[padded_exec_equiv_def] >> metis_tac[]) >>
          simp[]) >>
      fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality,
         le_key_address_def, memloc_runtime_region_def]) >>
  rpt strip_tac >> Cases_on `space` >> simp[le_read_address_def]
  >- metis_tac[padded_exec_equiv_mload] >>
  fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality,
     sload_def, contract_storage_def, tload_def, contract_transient_def]
QED

Theorem le_frozen_predecessor_phi_value:
  wf_function fn /\ fn_inst_wf fn /\ cfg_analyze fn = cfg_analyze original /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\ pre <> [] /\
  le_frozen_lattice_sound C original fn sites space result s0 /\
  compute_phi_action visit_supply m (cfg_analyze original) result key lbl inst =
    SOME (pa,visit_supply') /\
  bb.bb_label = pa.pa_join_lbl ==>
  ?pred pairs v w.
    u.vs_prev_bb = SOME pred /\
    MEM pred (cfg_preds_of (cfg_analyze original) pa.pa_join_lbl) /\
    pa.pa_phi_ops = mk_phi_ops_from_pairs pairs /\
    MAP FST pairs = cfg_preds_of (cfg_analyze original) pa.pa_join_lbl /\
    MEM (pred,v) pairs /\
    FLOOKUP (unwrap_load_lattice (df_boundary NONE result pred)) key = SOME [Var v] /\
    lookup_var v u = SOME w /\ le_key_read_at (sites pre u) space key u = SOME w
Proof
  strip_tac >>
  drule_all le_occ_prefix_phi_predecessor >> strip_tac >>
  `MEM prev.bb_label (cfg_preds_of (cfg_analyze original) pa.pa_join_lbl)` by metis_tac[] >>
  drule_all le_compute_phi_action_selected >> strip_tac >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _` mp_tac >>
  simp[le_frozen_lattice_sound_def] >> strip_tac >>
  `?w. le_key_read_at (sites pre u) space key u = SOME w /\ eval_operand (Var v) u = SOME w` by
    (qpat_x_assum `!i s pre bb u p suffix pred key op. _ ==> _`
      (qspecl_then [`i`, `s`, `pre`, `bb`, `u`, `p`, `suffix`, `prev.bb_label`,
        `key`, `Var v`] mp_tac) >> simp[]) >>
  qexistsl [`pairs`, `w`] >> gvs[eval_operand_def]
QED
