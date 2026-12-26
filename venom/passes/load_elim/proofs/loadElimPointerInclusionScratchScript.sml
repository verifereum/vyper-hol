Theory loadElimPointerInclusionScratch
Ancestors
  loadElimDefs loadElimTransferProvenance loadElimSupportHelpers
  loadElimOverwriteProofs loadElimSolverHelpers loadElimConvergence dfAnalyzeDefs dfAnalyzeProofs dfOverwriteProofs
  loadElimOriginHelpers loadElimRoundNames loadElimActionFreshness loadElimPhiCapture
  loadElimKeyShapeInvariant loadElimConfiguredGeneration
  venomInst venomWf venomWfProps venomExecProps venomFnInstsProofs
  ptrStaticDiscipline o2PtrRow ptrDiscipline memLocDefs pointerConfinedDefs pointerClosure
  concretizeAnalysisRoots makeSsaCurrentProps passSharedDefs irSupply passTransform
  finite_map list rich_list indexedLists pred_set

Triviality le_transfer_preserves_operand_support:
  (!key op. le_transfer_generates ctx inst key op ==> op IN vals) /\
  le_lattice_supported UNIV vals initial ==>
  le_lattice_supported UNIV vals (load_transfer ctx inst initial)
Proof
  simp[le_lattice_supported_def] >> rpt strip_tac >>
  drule le_transfer_lookup_origin >> strip_tac >> gvs[] >> metis_tac[]
QED

Triviality le_forward_fold_operand_support:
  !insts idx acc inst_map.
    (!i k op. MEM i insts /\ le_transfer_generates ctx i k op ==> op IN vals) /\
    le_lattice_supported UNIV vals acc /\
    (!k value. FLOOKUP inst_map k = SOME value ==>
        le_lattice_supported UNIV vals value) ==>
    le_lattice_supported UNIV vals
      (FST (df_fold_forward (load_transfer ctx) (lbl:string) insts idx acc inst_map)) /\
    (!k value. FLOOKUP
      (SND (df_fold_forward (load_transfer ctx) (lbl:string) insts idx acc inst_map))
        k = SOME value ==> le_lattice_supported UNIV vals value)
Proof
  Induct
  >- (simp[df_fold_forward_def, FLOOKUP_UPDATE] >> rpt strip_tac >>
      Cases_on `k = (lbl,idx)` >> gvs[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> simp[df_fold_forward_def] >>
  first_x_assum irule >> simp[FLOOKUP_UPDATE] >> rpt conj_tac
  >- metis_tac[MEM]
  >- (rpt strip_tac >> Cases_on `k = (lbl,idx)` >> gvs[] >> metis_tac[]) >>
  irule le_transfer_preserves_operand_support >> metis_tac[MEM]
QED

Triviality le_analyze_operand_support:
  (!i k op. MEM i (fn_insts fn) /\ le_transfer_generates ctx i k op ==>
     op IN vals) ==>
  (!lbl. le_lattice_supported UNIV vals (df_boundary NONE (load_analyze ctx fn) lbl)) /\
  !lbl n. le_lattice_supported UNIV vals (df_at NONE (load_analyze ctx fn) lbl n)
Proof
  strip_tac >>
  qabbrev_tac `covered = le_lattice_supported UNIV vals` >>
  `!lbl i. MEM i (case lookup_block lbl fn.fn_blocks of
     NONE => [] | SOME bb => bb.bb_instructions) ==> MEM i (fn_insts fn)` by
    (rpt gen_tac >> Cases_on `lookup_block lbl fn.fn_blocks` >>
     simp[] >> metis_tac[lookup_block_MEM, MEM_fn_insts]) >>
  `!st lbl.
     (!l. covered (df_boundary NONE st l)) ==> covered (SOME (le_input_map fn st lbl))` by
    (rpt strip_tac >> pure_rewrite_tac [GSYM le_joined_with_entry] >>
     irule df_joined_val_with_P >>
     simp[Abbr `covered`, load_edge_transfer_def, le_join_supported] >> reverse conj_tac
     >- (Cases_on `fn_entry_label fn` >> simp[]) >>
     rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
     simp[df_boundary_def]) >>
  qabbrev_tac `solved = SND (wl_iterate
      (\lbl old new. df_boundary NONE new lbl <> df_boundary NONE old lbl)
      (le_overwrite_process ctx fn) (cfg_succs_of (cfg_analyze fn))
      (cfg_analyze fn).cfg_dfs_pre (init_df_state NONE (fn_labels fn)))` >>
  `!lbl. covered (df_boundary NONE solved lbl)` by
    (qunabbrev_tac `solved` >>
     match_mp_tac (BETA_RULE (Q.INST
       [`P` |-> `\st. !lbl. covered (df_boundary NONE st lbl)`]
       le_overwrite_result_invariant)) >>
     simp[df_init_boundary, Abbr `covered`] >> rpt strip_tac >>
     simp[le_overwrite_boundary] >> IF_CASES_TAC >> simp[] >>
     pure_rewrite_tac [GSYM (Q.SPECL [`_`, `_`, `0`, `FEMPTY`]
       (Q.ISPEC `lbl:string` (Q.GEN `lbl` df_fold_forward_final)))] >>
     irule (cj 1 le_forward_fold_operand_support) >>
     simp[] >> metis_tac[]) >>
  conj_tac
  >- fs[le_analyze_boundary_result, Abbr `solved`, Abbr `covered`] >>
  rpt gen_tac >>
  `solved.ds_inst = FEMPTY` by
    (qunabbrev_tac `solved` >>
     match_mp_tac (BETA_RULE (Q.INST [`P` |-> `\st. st.ds_inst = FEMPTY`]
       le_overwrite_result_invariant)) >>
     simp[init_df_state_def, le_overwrite_process_def, df_process_block_with_def,
          pairTheory.ELIM_UNCURRY, AllCaseEqs()] >> rw[]) >>
  qpat_assum `Abbrev (solved = _)`
    (fn th => simp[load_analyze_def, df_analyze_with_def, GSYM le_overwrite_process_def,
      GSYM fn_labels_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[df_at_def, df_populate_inst_with_def, pairTheory.ELIM_UNCURRY] >>
  qmatch_goalsub_abbrev_tac `FOLDL fill solved keys_to_fill` >>
  `!key value. FLOOKUP (FOLDL fill solved keys_to_fill).ds_inst key = SOME value ==>
      covered value` suffices_by (strip_tac >> Cases_on `FLOOKUP (FOLDL fill solved keys_to_fill).ds_inst (lbl,n)` >>
        gvs[Abbr `covered`] >> metis_tac[]) >>
  qspecl_then [`keys_to_fill`, `fill`, `solved`,
    `\pst. !key value. FLOOKUP pst.ds_inst key = SOME value ==> covered value`]
    mp_tac makeSsaCurrentPropsTheory.FOLDL_preserves >>
  simp[Abbr `fill`, Abbr `covered`, df_fold_block_def, FLOOKUP_FUNION] >>
  impl_tac
  >- (rpt strip_tac >> gvs[AllCaseEqs()]
      >- metis_tac[] >>
      qmatch_asmsub_abbrev_tac `df_fold_forward _ _ insts _ joined _` >>
      irule (cj 2 le_forward_fold_operand_support) >>
      qexistsl_tac [`joined`, `ctx`, `0`, `FEMPTY`, `insts`, `key`, `x`] >>
      simp[Abbr `insts`, Abbr `joined`] >>
      conj_tac >- metis_tac[] >>
      pure_rewrite_tac [le_joined_with_entry] >>
      metis_tac[]) >>
  simp[]
QED

Triviality le_configured_load_output_untracked:
  ssa_form fn /\ r IN ptr_roots P fn /\ MEM inst (fn_insts fn) /\
  le_configured_context ctx /\ inst.inst_opcode = ctx.lctx_config.lc_load /\
  MEM out inst.inst_outputs ==>
  out NOTIN pointer_derived_vars fn {r}
Proof
  strip_tac >> drule_all le_configured_load_opcode >> strip_tac >>
  `r <> out` by
    (strip_tac >> gvs[] >>
     fs[ptr_roots_def, alloca_roots_def, inst_output_def, AllCaseEqs()] >>
     rename1 `other.inst_outputs = [r]` >>
     `other = inst` by metis_tac[ssa_outputs_same_inst, fn_insts_def, MEM] >>
     gvs[]) >>
  `pointer_derived_vars fn {r} SUBSET COMPL {out}` suffices_by
    simp[SUBSET_DEF] >>
  `!edge. MEM edge (fn_insts fn) /\ MEM out edge.inst_outputs ==>
       ~is_pointer_preserving_op edge.inst_opcode` by
    (rpt strip_tac >>
     `edge = inst` by metis_tac[ssa_outputs_same_inst, fn_insts_def] >>
     gvs[is_pointer_preserving_op_def]) >>
  irule ptr_derived_least >> simp[] >> metis_tac[]
QED

Triviality le_configured_store_value_untracked:
  o2_ptr_ok P fn /\ MEM inst (fn_insts fn) /\ le_configured_context ctx /\
  ctx.lctx_config.lc_store = SOME inst.inst_opcode /\
  inst.inst_operands = [addr; Var v] ==>
  v NOTIN fn_pv P fn
Proof
  strip_tac >> drule_all le_configured_store_opcode >> strip_tac >>
  qpat_x_assum `o2_ptr_ok P fn`
    (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (drule_then mp_tac) >>
  Cases_on `addr = Var v` >>
  gvs[ptr_use_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
      mem_read_ops_def, mem_write_ops_def] >>
  metis_tac[]
QED

Triviality le_pointer_lattice_support:
  o2_ptr_ok P fn /\ r IN ptr_roots P fn /\ ssa_form fn /\
  le_configured_context ctx ==>
  (!lbl. le_lattice_supported UNIV
    {op | !v. op = Var v ==> v NOTIN pointer_derived_vars fn {r}}
    (df_boundary NONE (load_analyze ctx fn) lbl)) /\
  (!lbl n. le_lattice_supported UNIV
    {op | !v. op = Var v ==> v NOTIN pointer_derived_vars fn {r}}
    (df_at NONE (load_analyze ctx fn) lbl n))
Proof
  strip_tac >> match_mp_tac le_analyze_operand_support >> simp[] >>
  rpt strip_tac >> gvs[le_transfer_generates_def]
  >- metis_tac[le_configured_load_output_untracked, MEM] >>
  `pointer_derived_vars fn {r} SUBSET fn_pv P fn` by
    (simp[fn_pv_def] >> irule ptr_derived_mono >> simp[ptr_roots_finite]) >>
  drule_all le_configured_store_value_untracked >> fs[SUBSET_DEF]
QED

Triviality le_rewritten_inst_pointer_source:
  le_lattice_supported UNIV {op | !v. op = Var v ==> v NOTIN pv} ll /\
  (!pa. MEM pa actions ==> pa.pa_phi_out NOTIN pv) /\
  is_pointer_preserving_op (load_elim_inst ctx actions ll inst).inst_opcode /\
  MEM (Var u) (load_elim_inst ctx actions ll inst).inst_operands /\ u IN pv ==>
  load_elim_inst ctx actions ll inst = inst
Proof
  strip_tac >> Cases_on `load_elim_inst ctx actions ll inst = inst` >- simp[] >>
  qpat_x_assum `load_elim_inst _ _ _ _ <> _`
    (fn neq => strip_assume_tac
      (MATCH_MP load_elim_inst_changed (CONJ (REFL (Term `load_elim_inst ctx actions ll inst`)) neq))) >>
  gvs[mk_assign_inst_def, mk_nop_inst_def, is_pointer_preserving_op_def,
      le_lattice_supported_def]
  >- (qpat_x_assum `!k vs. FLOOKUP _ _ = SOME _ ==> _` (drule_then mp_tac) >>
      simp[]) >>
  drule phi_action_lookup_member >> strip_tac >> metis_tac[]
QED

Triviality le_collected_phi_pointer_source:
  (!lbl. le_lattice_supported UNIV {op | !v. op = Var v ==> v NOTIN pv}
      (df_boundary NONE result lbl)) /\
  MEM pa (FST (collect_phi_actions su m ctx g result original cur)) /\
  MEM (Var u) pa.pa_phi_ops ==>
  u NOTIN pv
Proof
  strip_tac >> drule collect_phi_actions_member >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  gvs[le_phi_pairs_var_member, EVERY_MEM] >>
  first_x_assum drule >> simp[] >> strip_tac >>
  qpat_x_assum `!lbl. le_lattice_supported _ _ _` (qspec_then `lbl` mp_tac) >>
  simp[le_lattice_supported_def] >> disch_then (drule_then mp_tac) >> simp[]
QED

Triviality le_round_pointer_edges:
  (!lbl. le_lattice_supported UNIV {op | !v. op = Var v ==> v NOTIN pv}
      (df_boundary NONE result lbl)) /\
  (!lbl n. le_lattice_supported UNIV {op | !v. op = Var v ==> v NOTIN pv}
      (df_at NONE result lbl n)) /\
  pv SUBSET set su.irs_used_vars /\
  (!inst u v. MEM inst (fn_insts cur) /\
      is_pointer_preserving_op inst.inst_opcode /\
      MEM (Var u) inst.inst_operands /\ MEM v inst.inst_outputs /\ u IN pv ==>
      v IN pv) /\
  load_elim_one su ctx g result original cur = (cur',su') ==>
  pv SUBSET set su'.irs_used_vars /\
  (!inst u v. MEM inst (fn_insts cur') /\
      is_pointer_preserving_op inst.inst_opcode /\
      MEM (Var u) inst.inst_operands /\ MEM v inst.inst_outputs /\ u IN pv ==>
      v IN pv)
Proof
  strip_tac >>
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id cur) (PRE su.irs_next_inst)) ctx g result original cur` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (fn th => let val receipt = SYM th in
      assume_tac (MATCH_MP le_collected_block_bodies receipt) >>
      strip_assume_tac (MATCH_MP le_collected_action_freshness receipt) >>
      assume_tac (SIMP_RULE (srw_ss()) [receipt] (Q.INST
        [`m` |-> `MAX (fn_max_inst_id cur) (PRE su.irs_next_inst)`]
        (GENL [Term `pa:phi_action`, Term `u:string`] le_collected_phi_pointer_source))) >>
      fs[load_elim_one_def, receipt, pairTheory.UNCURRY, function_map_transform_def]
      end) >> gvs[] >>
  conj_tac >- (fs[SUBSET_DEF, MEM_APPEND] >> metis_tac[]) >>
  `!pa. MEM pa collected0 ==> pa.pa_phi_out NOTIN pv` by
    (fs[DISJOINT_ALT, SUBSET_DEF, MEM_MAP] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_x_assum `MEM inst (fn_insts (_ with fn_blocks := _))` mp_tac >>
  simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP, PULL_EXISTS,
       load_elim_block_def, load_phi_prepend_def] >>
  rpt strip_tac
  >- (drule phis_for_block_member >> strip_tac >> gvs[] >> metis_tac[]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  gvs[MEM_APPEND]
  >- (drule MEM_TAKE >> strip_tac >> metis_tac[MEM_fn_insts]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `MEM pair (MAPi _ _)` >> PairCases_on `pair` >>
  gvs[MEM_MAPi] >>
  rename1 `MEM (Var u) (load_elim_inst _ selected (df_at _ _ _ n) _).inst_operands` >>
  rename1 `MEM bb cur.fn_blocks` >>
  qabbrev_tac `cut = case lookup_block bb.bb_label original.fn_blocks of
      NONE => 0 | SOME orig => LENGTH bb.bb_instructions - LENGTH orig.bb_instructions` >>
  `MEM (EL n (DROP cut bb.bb_instructions)) (fn_insts cur)` by
    (irule MEM_fn_insts >> qexists_tac `bb` >> simp[] >>
     irule MEM_DROP_IMP >> qexists_tac `cut` >> irule EL_MEM >>
     fs[LENGTH_DROP, Abbr `cut`]) >>
  `!pa. MEM pa selected ==> pa.pa_phi_out NOTIN pv` by
    (gvs[SUBSET_DEF] >> metis_tac[]) >>
  qpat_x_assum `!lbl n. le_lattice_supported _ _ _`
    (qspecl_then [`bb.bb_label`, `n`] assume_tac) >>
  drule_all le_rewritten_inst_pointer_source >> strip_tac >>
  metis_tac[]
QED

Theorem load_elim_supplied_pointer_derived_subset:
  o2_ptr_ok P fn /\ r IN ptr_roots P fn /\ ssa_form fn /\
  set (fn_ir_vars fn) SUBSET set initial.irs_used_vars ==>
  pointer_derived_vars (FST (load_elim_function_supplied initial fn)) {r} SUBSET
    pointer_derived_vars fn {r}
Proof
  strip_tac >>
  qabbrev_tac `pv = pointer_derived_vars fn {r}` >>
  qabbrev_tac `keeps = \cur su. pv SUBSET set su.irs_used_vars /\
    !inst u v. MEM inst (fn_insts cur) /\ is_pointer_preserving_op inst.inst_opcode /\
      MEM (Var u) inst.inst_operands /\ MEM v inst.inst_outputs /\ u IN pv ==> v IN pv` >>
  `keeps fn initial` by
    (simp[Abbr `keeps`, Abbr `pv`] >> conj_tac
     >- (`pointer_derived_vars fn {r} SUBSET set (fn_ir_vars fn)` suffices_by
        metis_tac[SUBSET_TRANS] >>
       irule ptr_derived_least >>
         simp[fn_ir_vars_def, block_ir_vars_def, inst_ir_vars_def, MEM_FLAT, MEM_MAP,
              MEM_APPEND, PULL_EXISTS] >>
         imp_res_tac fn_insts_mem_block >>
         qspecl_then [`P`, `fn`] mp_tac (GENL [Term `P:string -> num -> bool`,
             Term `fn:ir_function`] ptr_roots_output_bound) >>
         simp[SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
         metis_tac[fn_insts_mem_block]) >>
     metis_tac[pointer_derived_vars_closed, FINITE_SING]) >>
  `!snapshot ctx graph cur su.
      le_configured_context snapshot /\ keeps cur su ==>
      keeps (FST (load_elim_one su ctx graph (load_analyze snapshot fn) fn cur))
            (SND (load_elim_one su ctx graph (load_analyze snapshot fn) fn cur))` by
    (rpt strip_tac >>
     Cases_on `load_elim_one su ctx graph (load_analyze snapshot fn) fn cur` >>
     rename1 `keeps (FST (next,su')) _` >> simp[] >>
     qpat_x_assum `keeps cur su` mp_tac >> simp[Abbr `keeps`] >> strip_tac >>
     mp_tac (Q.INST [`ctx` |-> `snapshot`] le_pointer_lattice_support) >>
     impl_tac >- fs[] >>
     qpat_assum `Abbrev (pv = _)` (fn th =>
       PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     strip_tac >>
     mp_tac (Q.INST [`result` |-> `load_analyze snapshot fn`, `g` |-> `graph`,
       `original` |-> `fn`, `cur'` |-> `next`] le_round_pointer_edges) >>
     simp[] >> impl_tac >- (first_assum ACCEPT_TAC) >> simp[]) >>
  `keeps (FST (load_elim_function_supplied initial fn))
         (SND (load_elim_function_supplied initial fn))` by
    (simp[load_elim_function_supplied_def, pairTheory.ELIM_UNCURRY] >>
     ntac 5 (qpat_assum `!snapshot ctx graph cur su. _ ==> keeps _ _` irule >>
       simp[le_mk_load_context_configured]) >>
     simp[]) >>
  irule ptr_derived_least >>
  qpat_x_assum `keeps (FST _) (SND _)` mp_tac >>
  simp[Abbr `keeps`] >> strip_tac >>
  simp[Abbr `pv`] >> metis_tac[pointer_derived_vars_roots, FINITE_SING, SUBSET_DEF, IN_SING]
QED

Theorem load_elim_pointer_derived_subset:
  o2_ptr_ok P fn /\ r IN ptr_roots P fn /\ ssa_form fn ==>
  pointer_derived_vars (load_elim_function fn) {r} SUBSET
    pointer_derived_vars fn {r}
Proof
  simp[load_elim_function_def] >> strip_tac >>
  irule load_elim_supplied_pointer_derived_subset >>
  simp[load_elim_census_supply_def] >> metis_tac[]
QED
