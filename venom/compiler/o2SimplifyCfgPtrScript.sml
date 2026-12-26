Theory o2SimplifyCfgPtr
Ancestors
  o2PtrRow o2PtrRowBase o2PassContract o2UnitShapeDefs o1PassContract
  o1ContractSimplifyCfg o1ContractSimplifyCfgSrcStatic simplifyCfgReachuses
  simplifyCfgWfssa simplifyCfgInvariant simplifyCfgPhiProps simplifyCfgStruct
  simplifyCfgPhiRepair simplifyCfgLabelProps simplifyCfgDefs simplifyCfgShape
  simplifyCfgCorrectness venomWf venomInst venomExecProofs cfgTransform
  ptrDiscipline unitShapeDefs fmpRestoreCheck fmpRestoreEraseProps
  venomInstIdsProps fmpStepStructural pointerConfinedDefs memLocDefs
  finite_map sorting list pred_set
  o1ContractMakeSsaPtrOk venomWeakSsaDefs simplifyCfgRetpc simplifyCfgBypassDataflow
  simplifyCfgGraphShape simplifyCfgRepairDataflow cfgTransformProps cfgWf
  o1LowerDloadClosure simplifyCfgOpaque pointerConfinedProps venomWfProps
  o2ReachablePtr allocaRemapSSA functionInlinerSiteShape venomExecSemantics
  makeSsaOriginInsert simplifyCfgPhiLabels simplifyCfgPhiPreds
  ptrStaticDiscipline

Theorem o2_scfg_reachuses_inv[local]:
  o1_fn_shape_at ShapeO2 C f /\ simplify_cfg_fn_ok f ==>
  scfg_reachuses_inv f
Proof
  simp[o1_fn_shape_at_def, fn_shape_ok_at_def, inst_shape_ok_at_def,
       scfg_reachuses_inv_def, simplify_cfg_fn_ok_phi_safe, EVERY_MEM] >>
  rpt strip_tac >> irule o2_label_positions_ok_jnz_condition_ok >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Theorem collapse_reachable_jnz[local]:
  !f lm vis l.
    scfg_collapse_inv f /\ all_reachable f ==>
    scfg_collapse_inv (FST (collapse_dfs f lm vis l)) /\
    all_reachable (FST (collapse_dfs f lm vis l))
Proof
  ho_match_mp_tac collapse_dfs_preserves_predicate >> conj_tac
  >- (rpt strip_tac
      >- metis_tac[do_merge_jump_collapse_inv] >>
      fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
      metis_tac[do_merge_jump_all_reachable_jnz]) >>
  rpt gen_tac >> strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ a.bb_label = l /\ b.bb_label = next` by
    metis_tac[lookup_block_member_label] >>
  gvs[] >> conj_tac
  >- metis_tac[chain_merge_collapse_inv] >>
  fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
  metis_tac[chain_merge_all_reachable]
QED

Theorem scfg_round_no_phi_collapse[local]:
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\
  clean = reachable_fn f /\ out = FST (simplify_cfg_round_with_labels f) ==>
  out = FST (collapse_dfs clean [] [] (THE (fn_entry_label f))) /\
  wf_function clean /\ EVERY no_phis clean.fn_blocks /\
  scfg_reachuses_inv out /\ EVERY no_phis out.fn_blocks /\ all_reachable out
Proof
  strip_tac >> gvs[] >>
  `wf_function f` by fs[scfg_reachuses_inv_def] >>
  Cases_on `fn_entry_label f`
  >- (Cases_on `f.fn_blocks` >> fs[wf_function_def, fn_has_entry_def, fn_entry_label_def, entry_block_def]) >>
  `reachable_fn f = remove_unreachable_blocks f` by
    simp[reachable_fn_no_phi_cleanup] >>
  qabbrev_tac `clean = remove_unreachable_blocks f` >>
  `EVERY no_phis clean.fn_blocks` by
    simp[Abbr `clean`, remove_unreachable_blocks_no_phi] >>
  `fix_all_phis clean = clean` by simp[fix_all_phis_no_phi_identity] >>
  `scfg_collapse_inv clean /\ all_reachable clean` by
    (drule repair_reachable_collapse_inv >>
     simp[Abbr `clean`, remove_unreachable_blocks_reachable]) >>
  `wf_function clean` by fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
  Cases_on `collapse_dfs clean [] [] x` >>
  rename1 `collapse_dfs clean [] [] x = (g, rest)` >> PairCases_on `rest` >>
  `scfg_collapse_inv g /\ all_reachable g` by
    (drule_all collapse_reachable_jnz >>
     disch_then (qspecl_then [`[]`, `[]`, `x`] mp_tac) >> simp[]) >>
  `EVERY no_phis g.fn_blocks` by
    metis_tac[collapse_dfs_no_phi, pairTheory.FST] >>
  `subst_block_labels_fn rest0 g = g` by
    (irule subst_block_labels_fn_inactive >>
     fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
     `EVERY (\entry. ~MEM (FST entry) (fn_labels g)) rest0` by
       (irule simplifyCfgWfssaTheory.collapse_dfs_sources_absent >>
        qexistsl_tac [`clean`, `x`, `[]`, `rest1`] >> fs[wf_function_def]) >>
     fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `reachable_fn g = g` by simp[reachable_fn_no_phi_all_reachable] >>
  `remove_unreachable_blocks g = g` by
    (fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
     metis_tac[reachable_fn_no_phi_cleanup]) >>
  Cases_on `rest0 = []` >>
  simp[simplify_cfg_round_with_labels_def, GSYM (Abbr `clean`),
       fix_all_phis_no_phi_identity] >>
  fs[scfg_collapse_inv_def]
QED

Theorem scfg_iter_no_phi_data_and_control[local]:
  (!g lm vis l. EVERY Q (fn_insts g) ==>
    EVERY Q (fn_insts (FST (collapse_dfs g lm vis l)))) ==>
  !n f. scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\
    (n <> 0 \/ all_reachable f) /\ EVERY Q (fn_insts (reachable_fn f)) ==>
    set (FILTER (\i. ~is_terminator i.inst_opcode)
      (fn_insts (FST (simplify_cfg_iter_with_labels n f)))) =
    set (FILTER (\i. ~is_terminator i.inst_opcode)
      (fn_insts (reachable_fn f))) /\
    EVERY Q (fn_insts (FST (simplify_cfg_iter_with_labels n f)))
Proof
  strip_tac >> Induct
  >- (simp[] >> gen_tac >> strip_tac >>
      `reachable_fn f = f` by simp[reachable_fn_no_phi_all_reachable] >>
      gvs[simplify_cfg_iter_with_labels_def]) >>
  simp[] >> gen_tac >> strip_tac >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (g, lm)` >>
  mp_tac (Q.INST [`clean` |-> `reachable_fn f`, `out` |-> `g`] scfg_round_no_phi_collapse) >>
  simp[] >> strip_tac >>
  `EVERY Q (fn_insts g)` by metis_tac[] >>
  `set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) =
   set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts (reachable_fn f)))` by
    metis_tac[collapse_dfs_data_insts] >>
  qpat_x_assum `g = FST (collapse_dfs _ _ _ _)` kall_tac >>
  Cases_on `g.fn_blocks = f.fn_blocks`
  >- (`fn_insts f = fn_insts g` by simp[fn_insts_def] >>
      simp[simplify_cfg_iter_with_labels_def]) >>
  `reachable_fn g = g` by simp[reachable_fn_no_phi_all_reachable] >>
  first_x_assum (qspec_then `g` mp_tac) >>
  Cases_on `simplify_cfg_iter_with_labels n g` >>
  simp[simplify_cfg_iter_with_labels_def]
QED

Theorem scfg_fn_no_phi_data_and_control[local]:
  (!g lm vis l. EVERY Q (fn_insts g) ==>
    EVERY Q (fn_insts (FST (collapse_dfs g lm vis l)))) /\
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\
  EVERY Q (fn_insts (reachable_fn f)) ==>
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts (simplify_cfg_fn f))) =
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts (reachable_fn f))) /\
  EVERY Q (fn_insts (simplify_cfg_fn f))
Proof
  strip_tac >> simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def] >>
  irule scfg_iter_no_phi_data_and_control >> simp[] >>
  fs[scfg_reachuses_inv_def, wf_function_def, fn_has_entry_def]
QED

Theorem scfg_no_phi_output[local]:
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks ==>
  fn_inst_wf (simplify_cfg_fn f) /\
  EVERY no_phis (simplify_cfg_fn f).fn_blocks /\
  reachable_fn (simplify_cfg_fn f) = simplify_cfg_fn f
Proof
  strip_tac >>
  drule (scfg_reachuses_inv_def |> iffLR) >> strip_tac >>
  `fn_inst_wf (simplify_cfg_fn f)` by
    (drule (simplify_cfg_iter_reachuses_inv |> SPEC_ALL) >>
     disch_then (qspec_then `LENGTH f.fn_blocks` mp_tac) >>
     simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def, scfg_reachuses_inv_def]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (fn_insts (simplify_cfg_fn f))` by
    (irule simplify_cfg_fn_no_phi >>
     fs[EVERY_MEM, no_phis_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[]) >>
  `EVERY no_phis (simplify_cfg_fn f).fn_blocks` by
    (fs[EVERY_MEM, no_phis_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[]) >>
  simp[] >>
  irule reachable_fn_no_phi_all_reachable >>
  simp[simplify_cfg_establishes_all_reachable]
QED

Theorem simplify_cfg_ptr_defs_ok_o2:
  !C P fn.
    o1_fn_shape_at ShapeO2 C fn /\ simplify_cfg_fn_ok fn /\
    EVERY no_phis fn.fn_blocks /\ ptr_defs_ok P (reachable_fn fn) ==>
    ptr_defs_ok P (simplify_cfg_fn fn) /\
    ptr_defs_ok P (reachable_fn (simplify_cfg_fn fn))
Proof
  rpt gen_tac >> strip_tac >>
  `scfg_reachuses_inv fn` by metis_tac[o2_scfg_reachuses_inv] >>
  drule_all scfg_no_phi_output >> strip_tac >> simp[] >>
  qabbrev_tac `Q = \i. is_terminator i.inst_opcode ==>
    !v. MEM (Var v) i.inst_operands ==> v IN fn_obs (reachable_fn fn)` >>
  `!a b i. Q i ==> Q (subst_label_inst a b i)` by
    (simp[Abbr `Q`, subst_label_inst_def, MEM_MAP, subst_label_op_var] >>
     metis_tac[]) >>
  `!i. Q i ==> Q (canon_jnz_inst i)` by
    metis_tac[Abbr `Q`, BETA_THM, canon_jnz_inst_shape, canon_jnz_inst_var_subset] >>
  `!a b i. Q i ==> Q (update_phi_bypass a b i)` by
    metis_tac[Abbr `Q`, BETA_THM, update_phi_bypass_opcode, update_phi_bypass_var_subset] >>
  `EVERY Q (fn_insts (reachable_fn fn))` by
    (simp[Abbr `Q`, EVERY_MEM] >> rpt strip_tac >> SIMP_TAC bool_ss [IN_DEF] >>
     irule (cj 1 fn_obs_rules) >> qexists_tac `i` >>
     simp[] >> drule terminator_opcode_cases >> strip_tac >> simp[]) >>
  `!h lm vis l. EVERY Q (fn_insts h) ==>
      EVERY Q (fn_insts (FST (collapse_dfs h lm vis l)))` by
    (mp_tac (Q.INST [`P` |-> `Q`] collapse_dfs_every) >> simp[]) >>
  mp_tac (Q.INST [`Q` |-> `Q`, `f` |-> `fn`] scfg_fn_no_phi_data_and_control) >>
  simp[] >> strip_tac >>
  qabbrev_tac `f = reachable_fn fn` >>
  qabbrev_tac `g = simplify_cfg_fn fn` >>
  `f.fn_name = g.fn_name` by
    (simp[Abbr `f`, Abbr `g`, reachable_fn_def] >>
     mp_tac (Q.INST [`func` |-> `fn`] simplify_cfg_fn_metadata) >>
     simp[fn_identity_metadata_eq_def]) >>
  `fn_pv P f = fn_pv P g /\ alloca_roots f = alloca_roots g` by
    metis_tac[fn_pv_data_eq, alloca_roots_data_eq] >>
  `!i. MEM i (fn_insts g) /\ ~is_terminator i.inst_opcode ==>
        MEM i (fn_insts f)` by
    (fs[EXTENSION, MEM_FILTER] >> metis_tac[]) >>
  `!v. fn_obs g v ==> fn_obs f v` by
    (`!h v. fn_obs h v ==> h = g ==> fn_obs f v` suffices_by metis_tac[] >>
     ho_match_mp_tac fn_obs_ind >>
     qpat_x_assum `EVERY Q _` mp_tac >>
     simp[Abbr `Q`, EVERY_MEM] >> strip_tac >>
     rpt conj_tac >> rpt strip_tac >> gvs[]
     >- (rename1 `MEM i (fn_insts g)` >> Cases_on `is_terminator i.inst_opcode`
         >- metis_tac[IN_DEF] >>
         irule (cj 1 fn_obs_rules) >> qexists_tac `i` >> simp[])
     >- (irule (cj 2 fn_obs_rules) >> goal_assum (drule_at Any) >>
         fs[is_terminator_def] >> metis_tac[]) >>
     rename1 `MEM w inst.inst_outputs` >>
     irule (cj 3 fn_obs_rules) >> qexistsl_tac [`inst`, `w`] >>
     `~is_terminator inst.inst_opcode` by simp[is_terminator_def] >>
     simp[]) >>
  fs[ptr_defs_ok_def] >> rpt strip_tac >>
  `~is_terminator inst.inst_opcode` by
    (Cases_on `is_terminator inst.inst_opcode` >> simp[] >> `inst_wf inst` by
       metis_tac[fn_inst_wf_fn_insts, EVERY_MEM] >>
     drule_all_then assume_tac terminator_no_outputs >> fs[]) >>
  `MEM inst (fn_insts f) /\ v IN fn_obs f` by metis_tac[IN_DEF] >>
  qpat_x_assum `!i v. MEM i (fn_insts f) /\ _ ==> _`
    (qspecl_then [`inst`, `v`] mp_tac) >> simp[]
QED

Triviality scfg_map_terminator_ptr_use_o2:
  is_terminator i.inst_opcode /\ ptr_use_o2_ok P pv i /\
  (!op v. change op = Var v <=> op = Var v) ==>
  ptr_use_o2_ok P pv (i with inst_operands := MAP change i.inst_operands)
Proof
  strip_tac >>
  `!v. change (Var v) = Var v` by metis_tac[] >>
  `!op v. Var v = change op <=> Var v = op` by metis_tac[] >>
  `!ops v. FILTER ($= (Var v)) (MAP change ops) = FILTER ($= (Var v)) ops` by
    (Induct >> simp[] >> rpt gen_tac >> Cases_on `Var v = h` >> gvs[]) >>
  `!ops v. MEM (Var v) (MAP change ops) <=> MEM (Var v) ops` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  drule terminator_opcode_cases >> strip_tac >>
  gvs[ptr_use_o2_ok_def, is_pointer_preserving_op_def,
      ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def] >>
  Cases_on `i.inst_operands` >> gvs[] >>
  Cases_on `t` >> gvs[] >> Cases_on `t'` >> gvs[] >> metis_tac[]
QED

Triviality scfg_subst_label_ptr_use_o2:
  is_terminator i.inst_opcode /\ ptr_use_o2_ok P pv i ==>
  ptr_use_o2_ok P pv (subst_label_inst a b i)
Proof
  simp[subst_label_inst_def] >> strip_tac >>
  irule scfg_map_terminator_ptr_use_o2 >> gvs[subst_label_op_var] >>
  metis_tac[subst_label_op_var]
QED

Triviality scfg_canon_control_ptr_use_o2:
  (is_terminator i.inst_opcode ==>
    i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP /\ ptr_use_o2_ok P pv i) ==>
  (is_terminator (canon_jnz_inst i).inst_opcode ==>
    (canon_jnz_inst i).inst_opcode <> DRET /\
    (canon_jnz_inst i).inst_opcode <> RETFMP /\ ptr_use_o2_ok P pv (canon_jnz_inst i))
Proof
  Cases_on `canon_jnz_inst i = i` >> simp[] >>
  drule canon_jnz_inst_changed >> strip_tac >> simp[] >>
  strip_tac >>
  qpat_x_assum `is_terminator _ ==> _` mp_tac >>
  gvs[is_terminator_def, ptr_use_o2_ok_def, ptr_addr_only_def,
      is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >> metis_tac[]
QED

Theorem scfg_collapse_control_ptr_use_o2[local]:
  !f lm vis l.
    EVERY (\i. is_terminator i.inst_opcode ==>
      i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP /\ ptr_use_o2_ok P pv i)
      (fn_insts f) ==>
    EVERY (\i. is_terminator i.inst_opcode ==>
      i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP /\ ptr_use_o2_ok P pv i)
      (fn_insts (FST (collapse_dfs f lm vis l)))
Proof
  ho_match_mp_tac collapse_dfs_every >> rpt conj_tac
  >- (simp[cfgTransformPropsTheory.subst_label_inst_fields] >> rpt strip_tac >>
      metis_tac[scfg_subst_label_ptr_use_o2])
  >- (simp[update_phi_bypass_opcode] >> rpt gen_tac >> strip_tac >> strip_tac >>
      `i.inst_opcode <> PHI` by metis_tac[is_terminator_not_phi] >>
      simp[update_phi_bypass_no_phi_identity]) >>
  (gen_tac >> MATCH_ACCEPT_TAC scfg_canon_control_ptr_use_o2)
QED

Theorem scfg_ptr_setfmp[local]:
  o2_ptr_ok P f /\ fn_inst_ids_distinct g /\
  (!i. MEM i (fn_insts g) /\ is_terminator i.inst_opcode ==>
    pre_fmp_opcode i.inst_opcode /\ i.inst_outputs = []) /\
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) =
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)) /\
  MEM j (fn_insts g) /\ j.inst_opcode = SETFMP ==> pre_fmp_syntax_ok g
Proof
  strip_tac >>
  `!i. ~is_terminator i.inst_opcode ==> (MEM i (fn_insts g) <=> MEM i (fn_insts f))` by
    (fs[EXTENSION, MEM_FILTER] >> metis_tac[]) >>
  `MEM j (fn_insts f)` by
    (qpat_x_assum `!i. ~is_terminator _ ==> _` (qspec_then `j` mp_tac) >>
     simp[is_terminator_def]) >>
  `pre_fmp_syntax_ok f` by
    (qpat_x_assum `o2_ptr_ok P f` mp_tac >> simp[o2_ptr_ok_def] >>
     strip_tac >> qpat_x_assum `!i. MEM i (fn_insts f) ==> _`
       (qspec_then `j` mp_tac) >> simp[is_terminator_def]) >>
  irule pre_fmp_syntax_ok_intro >> gen_tac >> strip_tac >>
  `~is_terminator i.inst_opcode` by metis_tac[] >>
  `MEM i (fn_insts f)` by metis_tac[] >>
  `i.inst_opcode = SETFMP` by metis_tac[pre_fmp_syntax_ok_opcode] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >> simp[] >>
  qexists_tac `alloc` >> simp[] >>
  `MEM alloc (fn_insts f)` by
    (qpat_x_assum `FILTER _ _ = [alloc]` (mp_tac o Q.AP_TERM `MEM alloc`) >>
     simp[MEM_FILTER]) >>
  `set (FILTER (\d. MEM v d.inst_outputs) (fn_insts g)) = {alloc}` by
    (simp[EXTENSION, MEM_FILTER] >> gen_tac >> eq_tac
     >- (strip_tac >> `~is_terminator x.inst_opcode` by metis_tac[MEM] >>
         `MEM x (fn_insts f)` by metis_tac[] >>
         qpat_x_assum `FILTER _ (fn_insts f) = [alloc]` (mp_tac o Q.AP_TERM `MEM x`) >>
         simp[MEM_FILTER]) >>
     simp[is_terminator_def]) >>
  `ALL_DISTINCT (fn_insts g)` by
    metis_tac[fn_inst_ids_distinct_all_distinct, ALL_DISTINCT_MAP] >>
  metis_tac[LIST_TO_SET_SING, FILTER_ALL_DISTINCT]
QED

Theorem simplify_cfg_ptr_ok_o2:
  !C P fn.
    o1_fn_shape_at ShapeO2 C fn /\ simplify_cfg_fn_ok fn /\
    EVERY no_phis fn.fn_blocks /\
    o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) ==>
    o2_ptr_ok P (simplify_cfg_fn fn) /\
    o2_ptr_ok P (reachable_fn (simplify_cfg_fn fn))
Proof
  rpt gen_tac >> strip_tac >>
  `scfg_reachuses_inv fn` by metis_tac[o2_scfg_reachuses_inv] >>
  drule_all scfg_no_phi_output >> strip_tac >> simp[] >>
  qabbrev_tac `Q = \i. is_terminator i.inst_opcode ==>
    i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP /\
    ptr_use_o2_ok P (fn_pv P (reachable_fn fn)) i` >>
  `!h lm vis l. EVERY Q (fn_insts h) ==>
      EVERY Q (fn_insts (FST (collapse_dfs h lm vis l)))` by
    simp[Abbr `Q`, scfg_collapse_control_ptr_use_o2] >>
  `EVERY Q (fn_insts (reachable_fn fn))` by
    (qpat_assum `o2_ptr_ok P (reachable_fn fn)` mp_tac >>
     simp[NoAsms, Abbr `Q`, EVERY_MEM, o2_ptr_ok_def] >>
     metis_tac[is_terminator_def]) >>
  mp_tac (Q.INST [`Q` |-> `Q`, `f` |-> `fn`] scfg_fn_no_phi_data_and_control) >>
  simp[] >> strip_tac >>
  qabbrev_tac `f = reachable_fn fn` >> qabbrev_tac `g = simplify_cfg_fn fn` >>
  `f.fn_name = g.fn_name /\ f.fn_forced_alloc_positions = g.fn_forced_alloc_positions` by
    (simp[Abbr `f`, Abbr `g`, reachable_fn_def] >>
     mp_tac (Q.INST [`func` |-> `fn`] simplify_cfg_fn_metadata) >>
     simp[fn_identity_metadata_eq_def, fn_static_input_eq_def]) >>
  `fn_pv P f = fn_pv P g /\ ptr_roots P f = ptr_roots P g /\
   alloca_roots f = alloca_roots g /\
   (!r. pointer_derived_vars f r = pointer_derived_vars g r)` by
    metis_tac[fn_pv_data_eq, ptr_roots_data_eq, alloca_roots_data_eq,
              pointer_derived_vars_data_eq] >>
  `!i. MEM i (fn_insts g) /\ ~is_terminator i.inst_opcode ==> MEM i (fn_insts f)` by
    (fs[EXTENSION, MEM_FILTER] >> metis_tac[]) >>
  `fn_inst_ids_distinct g` by
    (fs[scfg_reachuses_inv_def] >>
     metis_tac[Abbr `g`, simplify_cfg_preserves_wf_function, wf_function_def]) >>
  `!i. MEM i (fn_insts g) /\ is_terminator i.inst_opcode ==>
    i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP /\
    pre_fmp_opcode i.inst_opcode /\ i.inst_outputs = [] /\ ptr_use_o2_ok P (fn_pv P g) i` by
    (gen_tac >> strip_tac >>
     `inst_wf i` by metis_tac[fn_inst_wf_fn_insts, EVERY_MEM] >>
     qpat_x_assum `EVERY Q (fn_insts g)` mp_tac >>
     simp[NoAsms, Abbr `Q`, EVERY_MEM] >>
     disch_then (qspec_then `i` mp_tac) >> simp[] >> strip_tac >>
     simp[terminator_no_outputs] >>
     drule terminator_opcode_cases >> strip_tac >> fs[pre_fmp_opcode_def]) >>
  `!j. MEM j (fn_insts g) /\ j.inst_opcode = SETFMP ==> pre_fmp_syntax_ok g` by
    (gen_tac >> strip_tac >>
     mp_tac (Q.INST [`P` |-> `P`, `f` |-> `f`, `g` |-> `g`, `j` |-> `j`] scfg_ptr_setfmp) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `o2_ptr_ok P fn` kall_tac >>
  qpat_x_assum `o2_ptr_ok P f` mp_tac >>
  simp[o2_ptr_ok_def] >> strip_tac >> simp[] >> rpt conj_tac
  >- (gen_tac >> strip_tac >> Cases_on `is_terminator inst.inst_opcode`
      >- (qpat_assum `!i. MEM i (fn_insts g) /\ is_terminator _ ==> _`
            (drule_all_then strip_assume_tac) >>
          drule_all terminator_ptr_static_rows >> simp[] >>
          CCONTR_TAC >> fs[pre_fmp_opcode_def]) >>
      `MEM inst (fn_insts f)` by metis_tac[] >>
      qpat_x_assum `!i. MEM i (fn_insts f) ==> _` (qspec_then `inst` mp_tac) >>
      simp[] >> metis_tac[])
  >- (fs[affine_pointer_ops_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `~is_terminator inst.inst_opcode` by metis_tac[is_terminator_def] >>
      `?bb'. MEM bb' f.fn_blocks /\ MEM inst bb'.bb_instructions` by metis_tac[] >>
      rename1 `MEM bb0 f.fn_blocks` >>
      qpat_x_assum `!bb inst op1 op2. _` (qspecl_then [`bb0`, `inst`, `op1`, `op2`] mp_tac) >>
      simp[])
  >- (fs[phi_ptr_ok_def, no_phis_def, EVERY_MEM] >> metis_tac[]) >>
  rpt strip_tac >>
  `~is_terminator inst.inst_opcode` by
    (Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
     qpat_assum `!i. MEM i (fn_insts g) /\ is_terminator _ ==> _`
       (drule_all_then strip_assume_tac) >>
     drule_all terminator_ptr_static_rows >> simp[]) >>
  metis_tac[]
QED

(* Writer tests ignore PHI labels and see a singleton PHI as a copy. *)
val copy_op = ``\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI``;

val writer_test = ``\test.
  (!i. test i ==> i.inst_outputs <> [] /\ ~is_terminator i.inst_opcode /\
                   (i.inst_opcode = PHI ==> ?u. MEM (Var u) i.inst_operands)) /\
  (!i j. ^copy_op i /\ ^copy_op j /\ i.inst_outputs = j.inst_outputs /\
    (!u. MEM (Var u) i.inst_operands <=> MEM (Var u) j.inst_operands) ==>
    (test i <=> test j))``;

val collapse_shape = ``\f.
  wf_ssa f /\ wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  scfg_phi_safe f /\ fn_defs_reach_uses f /\ scfg_jnz_condition_ok f /\ all_reachable f``;

Triviality writer_test_fix_phi:
  ^writer_test test /\ inst_wf i ==>
  (test (fix_phi_inst ps i) <=>
   test (if i.inst_opcode = PHI then
           i with inst_operands := filter_phi_ops ps i.inst_operands
         else i))
Proof
  BETA_TAC >> strip_tac >> Cases_on `i.inst_opcode = PHI` >>
  simp[fix_phi_inst_def] >>
  `phi_well_formed (filter_phi_ops ps i.inst_operands)` by
    (irule filter_phi_ops_well_formed >> fs[inst_wf_def]) >>
  Cases_on `filter_phi_ops ps i.inst_operands` >> simp[]
  >- (eq_tac >> strip_tac >>
      qpat_x_assum `!i. test i ==> _` drule >> simp[]) >>
  rename1 `filter_phi_ops ps i.inst_operands = label::tail` >>
  Cases_on `tail` >- fs[phi_well_formed_def] >>
  rename1 `filter_phi_ops ps i.inst_operands = label::value::rest` >>
  Cases_on `rest` >> simp[] >>
  qpat_x_assum `!i j. _` irule >> simp[] >>
  Cases_on `label` >> Cases_on `value` >> fs[phi_well_formed_def]
QED

Triviality initial_writer_test:
  ^writer_test test /\ wf_function f /\ fn_inst_wf f ==>
  ((?i. MEM i (fn_insts (fix_all_phis (remove_unreachable_blocks f))) /\ test i) <=>
   (?i. MEM i (fn_insts (reachable_fn f)) /\ test i))
Proof
  strip_tac >>
  simp[retpc_initial_inst_mem, MEM_reachable_fn_insts, PULL_EXISTS] >>
  `!bb i. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions ==>
    (test (fix_phi_inst (reachable_preds f bb.bb_label) i) <=>
     test (reachable_inst f bb.bb_label i))` by
    (rpt strip_tac >> simp[reachable_inst_def] >>
     irule (BETA_RULE writer_test_fix_phi) >>
     fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality fix_reachable_writer_test:
  ^writer_test test /\ wf_ssa f /\ fn_inst_wf f ==>
  ((?i. MEM i (fn_insts (fix_all_phis f)) /\ test i) <=>
   (?i. MEM i (fn_insts f) /\ test i))
Proof
  BETA_TAC >> strip_tac >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, fix_all_phis_def, MEM_MAP,
       PULL_EXISTS, fix_phis_in_block_mem] >>
  `!bb i. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions ==>
    (test (fix_phi_inst (pred_labels f bb.bb_label) i) <=> test i)`
    suffices_by metis_tac[] >>
  rpt strip_tac >>
  Cases_on `i.inst_opcode = PHI` >> simp[fix_phi_inst_non_phi] >>
  `phi_edge_uses_wf f bb i` by
    (fs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]) >>
  `filter_phi_ops (pred_labels f bb.bb_label) i.inst_operands = i.inst_operands` by
    (irule filter_phi_ops_all_preds >>
     fs[phi_edge_uses_wf_def, pred_labels_edge] >> metis_tac[pairTheory.FST]) >>
  `inst_wf i` by
    (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  drule_all (BETA_RULE writer_test_fix_phi) >>
  disch_then (qspec_then `pred_labels f bb.bb_label` mp_tac) >> simp[]
QED

Triviality writer_test_chain:
  ^writer_test test /\ ^collapse_shape f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
        (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
        (bb_succs (merge_blocks a b)) ==>
  ((?i. MEM i (fn_insts g) /\ test i) <=> (?i. MEM i (fn_insts f) /\ test i))
Proof
  BETA_TAC >> strip_tac >> gvs[] >>
  irule retpc_chain_exists >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!i j. _` irule >>
  simp[subst_label_inst_def, MEM_MAP, subst_label_op_var]
QED

Triviality writer_test_bypass:
  ^writer_test test /\ ^collapse_shape f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  bb_succs b = [t] /\ lookup_block t f.fn_blocks = SOME target /\
  phi_values_agree a.bb_label b.bb_label target.bb_instructions /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  ((?i. MEM i (fn_insts g) /\ test i) <=> (?i. MEM i (fn_insts f) /\ test i))
Proof
  BETA_TAC >> strip_tac >>
  ho_match_mp_tac (BETA_RULE retpc_bypass_exists) >> simp[] >>
  rpt strip_tac >> Cases_on `i.inst_outputs = []`
  >- (qmatch_goalsub_abbrev_tac `test changed <=> test i` >>
      `changed.inst_outputs = []` by
        simp[Abbr `changed`, BETA_RULE retpc_bypass_output_fields] >>
      metis_tac[]) >>
  `inst_wf i` by
    (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `~is_terminator i.inst_opcode` by metis_tac[terminator_no_outputs] >>
  `a.bb_label <> b.bb_label` by
    metis_tac[can_bypass_jump_source_distinct] >>
  `!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
       j.inst_opcode = PHI ==> ALL_DISTINCT (MAP FST (phi_pairs j.inst_operands))` by
    (fs[wf_ssa_def, def_dominates_uses_def, phi_edge_uses_wf_def] >> metis_tac[]) >>
  drule_all (BETA_RULE retpc_bypass_data_fields) >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >> gvs[] >>
  qpat_x_assum `!i j. _` irule >> simp[]
QED

Triviality writer_test_try_bypass:
  ^writer_test test /\ ^collapse_shape f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  try_bypass f lm a succs = (g,lm',T) ==>
  ((?i. MEM i (fn_insts g) /\ test i) <=> (?i. MEM i (fn_insts f) /\ test i))
Proof
  BETA_TAC >> Induct_on `succs` >- simp[try_bypass_def] >>
  strip_tac >> gvs[Once try_bypass_def, AllCaseEqs()] >> rpt strip_tac
  >~ [`do_merge_jump _ _ _ _ = SOME _`] >-
    (rename1 `can_bypass_jump f a b` >>
     `bb_succs b = [HD (bb_succs b)]` by
       (fs[can_bypass_jump_def, num_succs_def] >>
        Cases_on `bb_succs b` >> gvs[] >>
        rename1 `bb_succs b = _::tail` >> Cases_on `tail` >> gvs[]) >>
     irule (BETA_RULE writer_test_bypass) >> simp[] >>
     goal_assum (drule_at Any) >> simp[] >>
     metis_tac[lookup_block_member_label]) >>
  first_x_assum irule >> asm_rewrite_tac[] >> simp[]
QED

Triviality writer_test_collapse:
  ^writer_test test /\ ^collapse_shape f ==>
  ((?i. MEM i (fn_insts (FST (collapse_dfs f lm vis lbl))) /\ test i) <=>
   (?i. MEM i (fn_insts f) /\ test i))
Proof
  BETA_TAC >> strip_tac >>
  qabbrev_tac `present = \g. ?i. MEM i (fn_insts g) /\ test i` >>
  qabbrev_tac `Q = \g. ^collapse_shape g /\ (present g <=> present f)` >>
  `Q (FST (collapse_dfs f lm vis lbl))` suffices_by simp[Abbr `Q`, Abbr `present`] >>
  mp_tac (BETA_RULE (Q.SPEC `Q` collapse_property_joint)) >>
  impl_tac
  >- (simp[Abbr `Q`, Abbr `present`] >> conj_tac
      >- (rpt gen_tac >> strip_tac >>
          qabbrev_tac `merged = func with fn_blocks :=
            update_succ_phi_labels b.bb_label a.bb_label
              (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label func.fn_blocks))
              (bb_succs (merge_blocks a b))` >>
          `MEM a func.fn_blocks /\ MEM b func.fn_blocks` by
            metis_tac[lookup_block_member_label] >>
          `^collapse_shape merged` by
            (BETA_TAC >> irule chain_merge_ssa_invariant_jnz >>
             qexistsl_tac [`a`, `b`, `func`] >> simp[Abbr `merged`]) >>
          RULE_ASSUM_TAC BETA_RULE >> simp[] >>
          mp_tac (Q.INST [`f` |-> `func`, `g` |-> `merged`]
                    (BETA_RULE writer_test_chain)) >>
          impl_tac
          >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `merged`])) >>
          strip_tac >> irule EQ_TRANS >>
          qexists_tac `?i. MEM i (fn_insts func) /\ test i` >>
          simp[]) >>
      rpt gen_tac >> strip_tac >>
      `^collapse_shape func'` by
        (BETA_TAC >> irule try_bypass_ssa_invariant_jnz >>
         goal_assum (drule_at Any) >> simp[]) >>
      RULE_ASSUM_TAC BETA_RULE >> simp[] >>
      mp_tac (Q.INST [`f` |-> `func`, `g` |-> `func'`]
                (BETA_RULE writer_test_try_bypass)) >>
      impl_tac
      >- (rpt conj_tac
          >~ [`try_bypass _ _ _ _ = _`] >- (goal_assum (drule_at Any) >> simp[]) >>
          first_assum ACCEPT_TAC) >>
      strip_tac >> irule EQ_TRANS >>
      qexists_tac `?i. MEM i (fn_insts func) /\ test i` >>
      simp[]) >>
  simp[Abbr `Q`]
QED

Triviality writer_repaired_collapse_shape:
  ssa_form f /\ scfg_collapse_inv f /\ all_reachable f /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) ==>
  ^collapse_shape f
Proof
  BETA_TAC >> simp[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
  strip_tac >> simp[] >>
  irule reachable_defs_reach_uses_wf_ssa >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `MEM inst (fn_insts f)` by metis_tac[mem_fn_insts_intro] >>
  `inst_wf inst` by metis_tac[fn_inst_wf_fn_insts, EVERY_MEM] >>
  `phi_well_formed inst.inst_operands` by gvs[inst_wf_def] >>
  simp[] >> gen_tac >> eq_tac
  >- (simp[fn_cfg_edge_def] >> strip_tac >>
      rename1 `pb.bb_label = pred` >>
      `fn_reachable f pb.bb_label /\ fn_reachable f bb.bb_label` by fs[all_reachable_def] >>
      `?op. resolve_phi pred inst.inst_operands = SOME op` by
        metis_tac[scfg_phi_safe_coverage] >>
      `?u. op = Var u` by metis_tac[resolve_phi_well_formed] >>
      metis_tac[resolve_phi_pair, pairTheory.FST]) >>
  rw[pairTheory.EXISTS_PROD] >> metis_tac[scfg_phi_preds_edge]
QED

Triviality writer_test_round:
  ^writer_test test /\ wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  scfg_phi_safe f /\ scfg_jnz_condition_ok f /\ ssa_weak f /\
  g = FST (simplify_cfg_round_with_labels f) ==>
  ^collapse_shape g /\
  ((?i. MEM i (fn_insts g) /\ test i) <=>
   (?i. MEM i (fn_insts (reachable_fn f)) /\ test i))
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `fn_entry_label f` >-
    fs[wf_function_def, fn_has_entry_def, fn_entry_label_def, entry_block_def, NULL_EQ] >>
  rename1 `fn_entry_label f = SOME entry` >>
  qabbrev_tac `ready = fix_all_phis (remove_unreachable_blocks f)` >>
  `scfg_reachuses_inv f /\ ssa_form f` by fs[scfg_reachuses_inv_def, ssa_weak_def] >>
  `^collapse_shape ready` by
    (BETA_TAC >> irule (BETA_RULE writer_repaired_collapse_shape) >>
     simp[Abbr `ready`, fix_all_phis_ssa, remove_unreachable_blocks_ssa,
          repair_reachable_collapse_inv] >>
     `!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
          ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))` by
       (fs[ssa_weak_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
     conj_tac
     >- (mp_tac (Q.INST [`f` |-> `remove_unreachable_blocks f`]
              (BETA_RULE simplifyCfgPhiLabelsTheory.fix_all_phis_phi_distinct)) >>
         impl_tac
         >- (conj_tac
             >- metis_tac[fn_inst_wf_fn_insts, remove_unreachable_blocks_fn_inst_wf] >>
             mp_tac (BETA_RULE remove_unreachable_blocks_phi_distinct) >> simp[]) >>
         simp[]) >>
     metis_tac[fix_all_phis_all_reachable, remove_unreachable_blocks_reachable,
               remove_unreachable_blocks_wf]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  Cases_on `collapse_dfs ready [] [] entry` >> PairCases_on `r` >>
  `^collapse_shape q` by
    (BETA_TAC >>
     qspecl_then [`ready`, `[]`, `[]`, `entry`] mp_tac
       (cj 1 collapse_ssa_invariant_joint_jnz) >> simp[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  `subst_block_labels_fn r0 q = q` by
    (irule collapse_dfs_subst_identity_jnz >> simp[] >>
     goal_assum (drule_at Any) >> simp[]) >>
  `remove_unreachable_blocks q = q` by
    (irule retpc_remove_normalized_identity >> fs[wf_function_def]) >>
  `g = fix_all_phis q` by
    (qpat_x_assum `g = _` SUBST1_TAC >>
     simp[simplify_cfg_round_with_labels_def, GSYM (Abbr `ready`)] >>
     Cases_on `r0 = []` >> simp[]) >>
  conj_tac
  >- (qpat_assum `g = fix_all_phis q` SUBST1_TAC >>
      mp_tac (Q.INST [`fn` |-> `q`] simplify_cfg_round_entry_ssa_invariant_jnz) >>
      simp[] >> fs[]) >>
  `(?i. MEM i (fn_insts g) /\ test i) <=> (?i. MEM i (fn_insts q) /\ test i)` by
    (qpat_assum `g = fix_all_phis q` (fn th => rewrite_tac[th]) >>
     irule (BETA_RULE fix_reachable_writer_test) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  `(?i. MEM i (fn_insts q) /\ test i) <=> (?i. MEM i (fn_insts ready) /\ test i)` by
    (mp_tac (Q.INST [`f` |-> `ready`, `lm` |-> `[]`,
                     `vis` |-> `[]`, `lbl` |-> `entry`]
                (BETA_RULE writer_test_collapse)) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
     simp[]) >>
  `(?i. MEM i (fn_insts ready) /\ test i) <=>
   (?i. MEM i (fn_insts (reachable_fn f)) /\ test i)` by
    (simp[Abbr `ready`] >> irule (BETA_RULE initial_writer_test) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  irule EQ_TRANS >> qexists_tac `?i. MEM i (fn_insts ready) /\ test i` >>
  simp[]
QED

Triviality writer_test_iter:
  !n f. ^writer_test test /\ ^collapse_shape f ==>
  ((?i. MEM i (fn_insts (FST (simplify_cfg_iter_with_labels n f))) /\ test i) <=>
   (?i. MEM i (fn_insts f) /\ test i))
Proof
  BETA_TAC >> Induct >- simp[simplify_cfg_iter_with_labels_def] >>
  gen_tac >> strip_tac >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (g,lm)` >>
  `ssa_weak f` by metis_tac[wf_ssa_ssa_weak] >>
  `reachable_fn f = f` by metis_tac[mssa_reachable_fn_identity] >>
  `^collapse_shape g /\
   ((?i. MEM i (fn_insts g) /\ test i) <=> (?i. MEM i (fn_insts f) /\ test i))` by
    (mp_tac (Q.INST [`g` |-> `g`] (BETA_RULE writer_test_round)) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
     simp[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  simp[simplify_cfg_iter_with_labels_def] >>
  Cases_on `g.fn_blocks = f.fn_blocks` >> simp[] >>
  Cases_on `simplify_cfg_iter_with_labels n g` >> simp[] >>
  first_x_assum (qspec_then `g` mp_tac) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  simp[]
QED

Triviality simplify_cfg_writer_test:
  ^writer_test test /\ wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  scfg_phi_safe f /\ scfg_jnz_condition_ok f /\ ssa_weak f ==>
  ((?i. MEM i (fn_insts (simplify_cfg_fn f)) /\ test i) <=>
   (?i. MEM i (fn_insts (reachable_fn f)) /\ test i))
Proof
  BETA_TAC >> strip_tac >>
  `?n. LENGTH f.fn_blocks = SUC n` by
    (Cases_on `f.fn_blocks` >> fs[wf_function_def, fn_has_entry_def]) >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (g,lm)` >>
  `^collapse_shape g /\
   ((?i. MEM i (fn_insts g) /\ test i) <=> (?i. MEM i (fn_insts (reachable_fn f)) /\ test i))` by
    (mp_tac (Q.INST [`g` |-> `g`] (BETA_RULE writer_test_round)) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
     simp[]) >>
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def,
       simplify_cfg_iter_with_labels_def] >>
  Cases_on `g.fn_blocks = f.fn_blocks`
  >- (fs[fn_insts_def] >> metis_tac[]) >>
  simp[] >> Cases_on `simplify_cfg_iter_with_labels n g` >> simp[] >>
  RULE_ASSUM_TAC BETA_RULE >>
  qspecl_then [`n`, `g`] mp_tac (BETA_RULE writer_test_iter) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  simp[]
QED

(* Label substitution is restricted to the instructions actually rewritten
   by the pass. In particular an INVOKE's callee label is preserved. *)
val inst_rewrites = ``\p.
  (!ps i. p i ==> p (fix_phi_inst ps i)) /\
  (!a b i. p i /\ (i.inst_opcode = PHI \/ is_terminator i.inst_opcode) ==>
     p (subst_label_inst a b i)) /\
  (!a b i. p i ==> p (update_phi_bypass a b i)) /\
  (!i. p i ==> p (canon_jnz_inst i)) /\
  (!lm i. p i ==> p (subst_block_labels_inst lm i))``;

Triviality filtered_round_every:
  ^inst_rewrites p /\
  (fn_entry_label f = NONE ==> EVERY p (fn_insts f)) /\
  EVERY p (fn_insts (fix_all_phis (remove_unreachable_blocks f))) ==>
  EVERY p (fn_insts (FST (simplify_cfg_round_with_labels f)))
Proof
  BETA_TAC >> strip_tac >>
  `!h lm vis lbl. EVERY p (fn_insts h) ==>
     EVERY p (fn_insts (FST (collapse_dfs h lm vis lbl)))` by
    (ho_match_mp_tac collapse_dfs_preserves_predicate >>
     conj_tac >> rpt strip_tac
     >- (irule do_merge_jump_every >> metis_tac[]) >>
     irule chain_merge_every >> metis_tac[]) >>
  simp[simplify_cfg_round_with_labels_def] >>
  Cases_on `fn_entry_label f` >> simp[] >>
  Cases_on `collapse_dfs (fix_all_phis (remove_unreachable_blocks f)) [] [] x` >>
  PairCases_on `r` >> simp[] >>
  `EVERY p (fn_insts q)` by metis_tac[pairTheory.FST] >>
  irule fix_all_phis_every >> simp[] >>
  irule remove_unreachable_blocks_every >>
  Cases_on `r0 = []` >> simp[] >>
  irule subst_block_labels_fn_every >> simp[]
QED

Triviality filtered_iter_every:
  ^inst_rewrites p ==>
  !n f. EVERY p (fn_insts f) ==>
    EVERY p (fn_insts (FST (simplify_cfg_iter_with_labels n f)))
Proof
  BETA_TAC >> strip_tac >> Induct >- simp[simplify_cfg_iter_with_labels_def] >>
  rpt strip_tac >> Cases_on `simplify_cfg_round_with_labels f` >>
  `EVERY p (fn_insts q)` by
    (`EVERY p (fn_insts (FST (simplify_cfg_round_with_labels f)))`
       suffices_by simp[] >>
     irule (BETA_RULE filtered_round_every) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       metis_tac[fix_all_phis_every, remove_unreachable_blocks_every])) >>
  simp[simplify_cfg_iter_with_labels_def] >>
  Cases_on `q.fn_blocks = f.fn_blocks` >> simp[] >>
  Cases_on `simplify_cfg_iter_with_labels n q` >>
  first_x_assum (qspec_then `q` mp_tac) >> simp[]
QED

Triviality filter_phi_ops_idempotent:
  !ps ops. filter_phi_ops ps (filter_phi_ops ps ops) = filter_phi_ops ps ops
Proof
  recInduct filter_phi_ops_ind >> rw[filter_phi_ops_def] >>
  Cases_on `x` >> gvs[filter_phi_ops_def]
QED

Triviality simplify_cfg_reachable_every:
  ^inst_rewrites p /\ wf_function f /\ EVERY p (fn_insts (reachable_fn f)) ==>
  EVERY p (fn_insts (simplify_cfg_fn f))
Proof
  BETA_TAC >> strip_tac >>
  `?n. LENGTH f.fn_blocks = SUC n` by
     (Cases_on `f.fn_blocks` >> fs[wf_function_def, fn_has_entry_def]) >>
  `fn_entry_label f <> NONE` by
    (Cases_on `f.fn_blocks` >> fs[fn_entry_label_def, entry_block_def]) >>
  `EVERY p (fn_insts (fix_all_phis (remove_unreachable_blocks f)))` by
    (simp[EVERY_MEM, retpc_initial_inst_mem, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
     `fix_phi_inst (reachable_preds f bb.bb_label) i =
      fix_phi_inst (reachable_preds f bb.bb_label) (reachable_inst f bb.bb_label i)` by
       simp[fix_phi_inst_def, reachable_inst_def, filter_phi_ops_idempotent, COND_RAND, COND_RATOR] >>
     pop_assum SUBST1_TAC >>
     metis_tac[MEM_reachable_fn_insts, EVERY_MEM]) >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  `EVERY p (fn_insts q)` by
    (`EVERY p (fn_insts (FST (simplify_cfg_round_with_labels f)))` suffices_by simp[] >>
     irule (BETA_RULE filtered_round_every) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def,
       simplify_cfg_iter_with_labels_def] >>
  Cases_on `q.fn_blocks = f.fn_blocks` >- fs[fn_insts_def] >>
  simp[] >> Cases_on `simplify_cfg_iter_with_labels n q` >> simp[] >>
  mp_tac (BETA_RULE filtered_iter_every) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`n`, `q`] mp_tac) >> simp[]
QED

val var_subset = ``\i j. !v. MEM (Var v) i.inst_operands ==> MEM (Var v) j.inst_operands``;

val ptr_inst_origin = ``\i j.
  i = j \/
  (j.inst_opcode = PHI /\
   ((i.inst_opcode = NOP /\ i.inst_outputs = [] /\ i.inst_operands = []) \/
    (^copy_op i /\ i.inst_outputs = j.inst_outputs /\ ^var_subset i j))) \/
  (is_terminator i.inst_opcode /\ is_terminator j.inst_opcode /\ ^var_subset i j)``;

Triviality ptr_inst_origin_trans:
  ^ptr_inst_origin i j /\ ^ptr_inst_origin j k ==> ^ptr_inst_origin i k
Proof
  BETA_TAC >> strip_tac >> gvs[is_terminator_def] >> metis_tac[]
QED

Triviality ptr_inst_origin_fix:
  ^ptr_inst_origin (fix_phi_inst ps i) i
Proof
  BETA_TAC >> Cases_on `i.inst_opcode = PHI` >> simp[fix_phi_inst_non_phi] >>
  simp[fix_phi_inst_def] >>
  Cases_on `filter_phi_ops ps i.inst_operands` >> simp[] >>
  rename1 `filter_phi_ops ps i.inst_operands = a::rest` >>
  Cases_on `rest` >> simp[]
  >- metis_tac[MEM_filter_phi_ops, MEM] >>
  rename1 `filter_phi_ops ps i.inst_operands = a::b::rest` >>
  Cases_on `rest` >> simp[] >>
  metis_tac[MEM_filter_phi_ops, MEM]
QED

Triviality ptr_inst_origin_label:
  i.inst_opcode = PHI \/ is_terminator i.inst_opcode ==>
  ^ptr_inst_origin (subst_label_inst a b i) i
Proof
  BETA_TAC >> simp[subst_label_inst_def, MEM_MAP, subst_label_op_var] >>
  metis_tac[]
QED

Triviality ptr_inst_origin_bypass:
  ^ptr_inst_origin (update_phi_bypass a b i) i
Proof
  BETA_TAC >> Cases_on `i.inst_opcode = PHI` >>
  simp[update_phi_bypass_non_phi, update_phi_bypass_shape] >>
  metis_tac[update_phi_bypass_var_subset]
QED

Triviality ptr_inst_origin_canon:
  ^ptr_inst_origin (canon_jnz_inst i) i
Proof
  BETA_TAC >> Cases_on `canon_jnz_inst i = i` >> simp[] >>
  drule canon_jnz_inst_changed >> strip_tac >> simp[is_terminator_def] >>
  metis_tac[canon_jnz_inst_var_subset]
QED

Triviality ptr_inst_origin_labels:
  ^ptr_inst_origin (subst_block_labels_inst lm i) i
Proof
  BETA_TAC >> Cases_on `is_block_label_opcode i.inst_opcode` >>
  simp[subst_block_labels_inst_def, subst_label_map_inst_def, MEM_MAP,
       subst_label_map_op_var_iff] >>
  fs[is_block_label_opcode_def, is_terminator_def] >> metis_tac[subst_label_map_op_var_iff]
QED

val expand_origin =
  qpat_x_assum `Abbrev (origin = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  BETA_TAC;

Triviality simplify_cfg_reachable_inst_origin:
  wf_function f /\ MEM i (fn_insts (simplify_cfg_fn f)) ==>
  ?j. MEM j (fn_insts (reachable_fn f)) /\ ^ptr_inst_origin i j
Proof
  BETA_TAC >> strip_tac >>
  qabbrev_tac `origin = ^ptr_inst_origin` >>
  `!i j k. origin i j /\ origin j k ==> origin i k` by
    (expand_origin >> rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE ptr_inst_origin_trans)) >>
  `!i. origin i i` by simp[Abbr `origin`] >>
  `!ps i. origin (fix_phi_inst ps i) i` by
    (expand_origin >> rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE ptr_inst_origin_fix)) >>
  `!a b i. i.inst_opcode = PHI \/ is_terminator i.inst_opcode ==>
      origin (subst_label_inst a b i) i` by
    (expand_origin >> rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE ptr_inst_origin_label)) >>
  `!a b i. origin (update_phi_bypass a b i) i` by
    (expand_origin >> rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE ptr_inst_origin_bypass)) >>
  `!i. origin (canon_jnz_inst i) i` by
    (expand_origin >> gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE ptr_inst_origin_canon)) >>
  `!lm i. origin (subst_block_labels_inst lm i) i` by
    (expand_origin >> rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE ptr_inst_origin_labels)) >>
  qabbrev_tac `p = \i. ?j. MEM j (fn_insts (reachable_fn f)) /\ origin i j` >>
  `EVERY p (fn_insts (simplify_cfg_fn f))` suffices_by
    (simp[EVERY_MEM, Abbr `p`] >> strip_tac >>
     first_x_assum drule >> simp[Abbr `origin`]) >>
  irule (BETA_RULE simplify_cfg_reachable_every) >>
  simp[Abbr `p`, EVERY_MEM] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

Theorem simplify_cfg_reachable_nonterm_no_phi:
  wf_function f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  MEM i (fn_insts (simplify_cfg_fn f)) /\ ~is_terminator i.inst_opcode ==>
  MEM i (fn_insts (reachable_fn f))
Proof
  strip_tac >> drule_all simplify_cfg_reachable_inst_origin >>
  BETA_TAC >> strip_tac >> gvs[] >>
  drule reachable_fn_insts_mem >> strip_tac >>
  fs[reachable_inst_fields, EVERY_MEM] >> metis_tac[]
QED

Theorem simplify_cfg_reachable_pv_subset_no_phi:
  wf_function f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) ==>
  fn_pv P (simplify_cfg_fn f) SUBSET fn_pv P (reachable_fn f)
Proof
  strip_tac >>
  qabbrev_tac `g = simplify_cfg_fn f` >>
  qabbrev_tac `r = reachable_fn f` >>
  `g.fn_name = r.fn_name` by
    (mp_tac (Q.INST [`func` |-> `f`] simplify_cfg_fn_metadata) >>
     simp[fn_identity_metadata_eq_def, reachable_fn_def, Abbr `g`, Abbr `r`]) >>
  `!i. MEM i (fn_insts g) /\ ~is_terminator i.inst_opcode ==>
       MEM i (fn_insts r)` by metis_tac[simplify_cfg_reachable_nonterm_no_phi] >>
  `ptr_roots P g SUBSET ptr_roots P r` by
    (simp[ptr_roots_def, alloca_roots_def, SUBSET_DEF] >>
     metis_tac[is_terminator_def]) >>
  PURE_REWRITE_TAC[fn_pv_def] >> irule pointer_derived_vars_least >>
  simp[FINITE_ptr_roots] >> conj_tac
  >- (rpt strip_tac >>
      `~is_terminator inst.inst_opcode` by
        (Cases_on `inst.inst_opcode` >> gvs[is_pointer_preserving_op_def, is_terminator_def]) >>
      `MEM inst (fn_insts r)` by metis_tac[] >>
      irule pointer_derived_vars_forward >> simp[FINITE_ptr_roots] >>
      qexistsl_tac [`inst`, `u`] >> simp[]) >>
  irule SUBSET_TRANS >> qexists_tac `ptr_roots P r` >>
  simp[SUBSET_DEF, roots_in_pointer_derived_vars, FINITE_ptr_roots]
QED

Theorem simplify_cfg_no_ptr_eq:
  wf_function f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  no_ptr_eq P (reachable_fn f) ==> no_ptr_eq P (simplify_cfg_fn f)
Proof
  strip_tac >> drule_all simplify_cfg_reachable_pv_subset_no_phi >>
  simp[SUBSET_DEF, no_ptr_eq_def] >> rpt strip_tac >>
  `MEM inst (fn_insts (reachable_fn f))` by
    (irule simplify_cfg_reachable_nonterm_no_phi >> simp[is_terminator_def]) >>
  fs[no_ptr_eq_def] >> metis_tac[]
QED

Triviality terminator_not_copy_or_dalloca:
  is_terminator op ==> op <> ASSIGN /\ op <> PHI /\ op <> DALLOCA
Proof
  Cases_on `op` >> simp[is_terminator_def]
QED

Triviality simplify_cfg_reachable_obs:
  wf_function f ==> fn_obs (simplify_cfg_fn f) SUBSET fn_obs (reachable_fn f)
Proof
  strip_tac >> simp[SUBSET_DEF, IN_DEF] >>
  `!g v. fn_obs g v ==> g = simplify_cfg_fn f ==> fn_obs (reachable_fn f) v`
    suffices_by metis_tac[] >>
  ho_match_mp_tac fn_obs_ind >> rpt conj_tac >> rpt strip_tac >> gvs[]
  >- (drule_all simplify_cfg_reachable_inst_origin >> BETA_TAC >> strip_tac >>
      gvs[] >> irule (CONJUNCT1 fn_obs_rules)
      >- (qexists `inst` >> simp[]) >>
      qexists `j` >>
      metis_tac[terminator_not_copy_or_dalloca])
  >- (drule_all simplify_cfg_reachable_inst_origin >> BETA_TAC >> strip_tac >>
      gvs[is_terminator_def] >> irule (el 2 (CONJUNCTS fn_obs_rules)) >>
      qexists `inst` >> simp[]) >>
  drule_all simplify_cfg_reachable_inst_origin >> BETA_TAC >> strip_tac >>
  gvs[is_terminator_def] >> irule (List.last (CONJUNCTS fn_obs_rules)) >>
  metis_tac[]
QED

Triviality pointer_edge_writer_test:
  ^writer_test
    (\i. is_pointer_preserving_op i.inst_opcode /\ MEM (Var u) i.inst_operands /\
         MEM v i.inst_outputs)
Proof
  BETA_TAC >> conj_tac
  >- (rpt strip_tac >> Cases_on `i.inst_outputs` >> gvs[] >>
      Cases_on `i.inst_opcode` >> gvs[is_pointer_preserving_op_def, is_terminator_def] >> metis_tac[]) >>
  rpt strip_tac >> gvs[is_pointer_preserving_op_def] >> metis_tac[]
QED

Triviality ordinary_writer_test:
  ~^copy_op i /\ ~is_terminator i.inst_opcode /\ i.inst_outputs <> [] ==>
  ^writer_test ($= i)
Proof
  BETA_TAC >> strip_tac >> conj_tac >- (rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >> eq_tac >> strip_tac >> gvs[]
QED

Triviality pointer_closure_cong:
  (!u v. (?i. MEM i (fn_insts f) /\ is_pointer_preserving_op i.inst_opcode /\
               MEM (Var u) i.inst_operands /\ MEM v i.inst_outputs) <=>
         (?i. MEM i (fn_insts g) /\ is_pointer_preserving_op i.inst_opcode /\
               MEM (Var u) i.inst_operands /\ MEM v i.inst_outputs)) /\ FINITE roots ==>
  pointer_derived_vars f roots = pointer_derived_vars g roots
Proof
  strip_tac >> irule SUBSET_ANTISYM >> conj_tac >>
  irule pointer_derived_vars_least >> simp[SUBSET_DEF, roots_in_pointer_derived_vars] >>
  rpt strip_tac >>
  irule pointer_derived_vars_forward >> simp[] >> metis_tac[]
QED

Triviality simplify_cfg_reachable_pointer_graph:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  scfg_phi_safe f /\ scfg_jnz_condition_ok f /\ ssa_weak f /\
  g = simplify_cfg_fn f /\ r = reachable_fn f ==>
  ptr_roots P g = ptr_roots P r /\ alloca_roots g = alloca_roots r /\
  (!roots. FINITE roots ==> pointer_derived_vars g roots = pointer_derived_vars r roots)
Proof
  strip_tac >>
  `!i v. (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM) /\
       inst_output i = SOME v ==>
       (MEM i (fn_insts g) <=> MEM i (fn_insts r))` by
    (rpt strip_tac >>
     mp_tac (BETA_RULE (Q.INST [`test` |-> `($= i)`] simplify_cfg_writer_test)) >>
     simp[] >>
     `i.inst_outputs <> []` by fs[inst_output_def, AllCaseEqs()] >>
     `^writer_test ($= i)` by
       (irule ordinary_writer_test >> BETA_TAC >> simp[is_terminator_def]) >>
     RULE_ASSUM_TAC BETA_RULE >>
     metis_tac[]) >>
  `g.fn_name = r.fn_name` by
    (mp_tac (Q.INST [`func` |-> `f`] simplify_cfg_fn_metadata) >>
     simp[fn_identity_metadata_eq_def, reachable_fn_def]) >>
  `alloca_roots g = alloca_roots r` by
    (simp[alloca_roots_def, EXTENSION] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (simp[ptr_roots_def, EXTENSION] >> metis_tac[]) >>
  rpt strip_tac >> irule pointer_closure_cong >> simp[] >> rpt gen_tac >>
  qabbrev_tac `test = \i. is_pointer_preserving_op i.inst_opcode /\
    MEM (Var u) i.inst_operands /\ MEM v i.inst_outputs` >>
  `^writer_test test` by
    (qpat_x_assum `Abbrev (test = _)`
       (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     BETA_TAC >> MATCH_ACCEPT_TAC (CONV_RULE (DEPTH_CONV BETA_CONV) pointer_edge_writer_test)) >>
  mp_tac (BETA_RULE (Q.INST [`test` |-> `test`, `f` |-> `f`] simplify_cfg_writer_test)) >>
  impl_tac >- (RULE_ASSUM_TAC BETA_RULE >>
    qpat_x_assum `(!i. test i ==> _) /\ _` strip_assume_tac >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[Abbr `test`]
QED

Theorem simplify_cfg_reachable_pv_obs_agree:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
  scfg_phi_safe fn /\ scfg_jnz_condition_ok fn /\ ssa_weak fn /\
  first_block_no_phi fn /\ o2_ptr_ok P fn /\
  v IN fn_obs (simplify_cfg_fn fn) ==>
  v IN fn_obs (reachable_fn fn) /\
  (v IN fn_pv P (simplify_cfg_fn fn) <=> v IN fn_pv P (reachable_fn fn))
Proof
  strip_tac >>
  conj_tac >- metis_tac[simplify_cfg_reachable_obs, SUBSET_DEF] >>
  mp_tac (Q.INST [`f` |-> `fn`, `g` |-> `simplify_cfg_fn fn`,
    `r` |-> `reachable_fn fn`, `P` |-> `P`] simplify_cfg_reachable_pointer_graph) >>
  simp[fn_pv_def, FINITE_ptr_roots]
QED

Triviality scfg_ptr_defs_ssa:
  ssa_form f ==> ptr_defs_ok P f
Proof
  simp[ptr_defs_ok_def] >> rpt strip_tac >>
  `!j. MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> j = inst` by
    metis_tac[ssa_unique_output] >>
  `!j. MEM j (fn_insts f) /\ inst_output j = SOME v ==> j = inst` by
    (rpt strip_tac >> first_x_assum irule >> fs[inst_output_def, AllCaseEqs()]) >>
  `inst.inst_opcode <> ALLOCA ==> v NOTIN alloca_roots f` by
    (simp[alloca_roots_def] >> rpt strip_tac >>
     `inst' = inst` by metis_tac[] >> gvs[]) >>
  Cases_on `v IN ptr_roots P f`
  >- (fs[ptr_roots_def] >> metis_tac[alloca_roots_def, GSPECIFICATION]) >>
  qpat_x_assum `v IN fn_pv P f` mp_tac >>
  simp[fn_pv_def, pointer_derived_vars_def] >> strip_tac >>
  drule pointer_use_vars_mem_char >> strip_tac
  >- fs[MEM_SET_TO_LIST, FINITE_ptr_roots] >>
  imp_res_tac mem_fn_insts_intro >>
  metis_tac[fn_pv_def, pointer_derived_vars_def]
QED

Triviality scfg_reachable_nonalloca_roots:
  ssa_form f ==>
  ptr_roots P (reachable_fn f) DIFF alloca_roots (reachable_fn f) SUBSET
  ptr_roots P f DIFF alloca_roots f
Proof
  strip_tac >> simp[SUBSET_DEF] >> rpt strip_tac
  >- metis_tac[reachable_ptr_root_subsets, SUBSET_DEF] >>
  fs[ptr_roots_def, alloca_roots_def] >>
  `(reachable_fn f).fn_name = f.fn_name` by simp[reachable_fn_def] >>
  gvs[] >>
  `!i. MEM i (fn_insts (reachable_fn f)) /\ i.inst_opcode <> PHI ==>
       MEM i (fn_insts f)` by metis_tac[reachable_fn_insts_nonphi] >>
  `!i. inst_output i = SOME x ==> MEM x i.inst_outputs` by
    simp[inst_output_def, AllCaseEqs()] >>
  `!i j. MEM i (fn_insts f) /\ MEM j (fn_insts f) /\
         inst_output i = SOME x /\ inst_output j = SOME x ==> i = j` by
    metis_tac[ssa_unique_output] >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[] >>
  rename1 `MEM a (fn_insts f)` >>
  rename1 `MEM b (fn_insts (reachable_fn f))` >>
  `b.inst_opcode <> PHI` by simp[] >>
  `b = a` by metis_tac[] >> gvs[]
QED

Triviality scfg_data_source:
  wf_function f /\ MEM i (fn_insts (simplify_cfg_fn f)) /\
  ~is_terminator i.inst_opcode /\ ~^copy_op i /\
  (i.inst_opcode = NOP ==> i.inst_outputs <> [] \/ i.inst_operands <> []) ==>
  MEM i (fn_insts f)
Proof
  BETA_TAC >> strip_tac >>
  drule_all simplify_cfg_reachable_inst_origin >> BETA_TAC >> strip_tac >>
  gvs[] >> metis_tac[reachable_fn_insts_nonphi]
QED

Triviality scfg_phi_source:
  wf_function f /\ MEM i (fn_insts (simplify_cfg_fn f)) /\ i.inst_opcode = PHI ==>
  ?j. MEM j (fn_insts f) /\ j.inst_opcode = PHI /\
      i.inst_outputs = j.inst_outputs /\ ^var_subset i j
Proof
  BETA_TAC >> strip_tac >>
  drule_all simplify_cfg_reachable_inst_origin >> BETA_TAC >> strip_tac >>
  gvs[is_terminator_def] >>
  drule reachable_fn_insts_mem >> strip_tac >>
  gvs[reachable_inst_fields] >>
  metis_tac[reachable_inst_fields, reachable_fn_insts_operand]
QED

Triviality scfg_ptr_use_observed:
  (!v. MEM (Var v) i.inst_operands ==> (v IN pv <=> v IN pv')) /\
  ptr_use_o2_ok P pv i ==> ptr_use_o2_ok P pv' i
Proof
  simp[ptr_use_o2_ok_def] >> strip_tac >> conj_tac
  >- (strip_tac >> res_tac >> goal_assum drule >> simp[] >>
      ntac 2 gen_tac >> strip_tac >>
      `MEM (Var v) i.inst_operands` by
         (fs[decode_invoke_def, AllCaseEqs()] >> metis_tac[EL_MEM, MEM]) >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!v. _ ==> ptr_addr_only v i` irule >>
  conj_tac >- metis_tac[] >>
  simp[] >> strip_tac >> first_x_assum irule >>
  gvs[] >> metis_tac[MEM]
QED

Triviality scfg_terminator_ptr_subset:
  is_terminator i.inst_opcode /\ pv' SUBSET pv /\
  ptr_use_o2_ok P pv i ==> ptr_use_o2_ok P pv' i
Proof
  strip_tac >> drule terminator_opcode_cases >> strip_tac >>
  gvs[ptr_use_o2_ok_def, SUBSET_DEF] >> metis_tac[]
QED

Triviality scfg_control_ptr_use_from_weak:
  wf_function f /\ o2_ptr_ok P f /\ pv SUBSET fn_pv P f ==>
  EVERY (\i. is_terminator i.inst_opcode ==>
    i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP /\ ptr_use_o2_ok P pv i)
    (fn_insts (simplify_cfg_fn f))
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `\i. is_terminator i.inst_opcode ==>
    i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP /\ ptr_use_o2_ok P pv i`]
    (BETA_RULE simplify_cfg_reachable_every)) >>
  BETA_TAC >> impl_tac >- (
    rpt conj_tac
    >- (simp[simplifyCfgStructTheory.fix_phi_inst_terminator] >> rpt strip_tac >>
        `i.inst_opcode <> PHI` by metis_tac[is_terminator_not_phi] >>
        fs[fix_phi_inst_non_phi])
    >- (simp[cfgTransformPropsTheory.subst_label_inst_fields] >>
        metis_tac[scfg_subst_label_ptr_use_o2])
    >- (simp[update_phi_bypass_opcode] >> rpt strip_tac >>
        `i.inst_opcode <> PHI` by metis_tac[is_terminator_not_phi] >>
        fs[update_phi_bypass_non_phi])
    >- (gen_tac >> MATCH_ACCEPT_TAC scfg_canon_control_ptr_use_o2)
    >- (rpt gen_tac >> strip_tac >> Cases_on `is_block_label_opcode i.inst_opcode` >>
        simp[subst_block_labels_inst_def, subst_label_map_inst_def] >> rpt strip_tac >>
        irule scfg_map_terminator_ptr_use_o2 >>
        metis_tac[subst_label_map_op_var_iff])
    >- first_assum ACCEPT_TAC >>
    simp[EVERY_MEM] >> rpt strip_tac >>
    `i.inst_opcode <> PHI` by metis_tac[is_terminator_not_phi] >>
    `MEM i (fn_insts f)` by metis_tac[reachable_fn_insts_nonphi] >>
    qpat_x_assum `o2_ptr_ok P f` (mp_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
    strip_tac >> qpat_x_assum `!inst. MEM inst (fn_insts f) ==> _`
      (qspec_then `i` mp_tac) >> simp[] >>
    `i.inst_opcode <> SETFMP` by (strip_tac >> gvs[is_terminator_def]) >>
    simp[] >> metis_tac[scfg_terminator_ptr_subset]) >>
  simp[]
QED

Triviality scfg_ptr_setfmp_weak:
  g = simplify_cfg_fn f /\ wf_function f /\ wf_function g /\ fn_inst_wf g /\
  wf_ssa g /\ all_reachable g /\ o2_ptr_ok P f /\
  (!i. MEM i (fn_insts g) /\ is_terminator i.inst_opcode ==>
       i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP) /\
  MEM j (fn_insts g) /\ j.inst_opcode = SETFMP ==> pre_fmp_syntax_ok g
Proof
  strip_tac >>
  `!i. MEM i (fn_insts g) /\ ~pre_fmp_opcode i.inst_opcode /\
       ~is_terminator i.inst_opcode ==> MEM i (fn_insts f)` by
    (rpt strip_tac >> irule scfg_data_source >> simp[] >>
     gvs[pre_fmp_opcode_def, is_terminator_def]) >>
  `MEM j (fn_insts f)` by (first_x_assum irule >> simp[pre_fmp_opcode_def, is_terminator_def]) >>
  `pre_fmp_syntax_ok f` by
    (qpat_x_assum `o2_ptr_ok P f` mp_tac >> simp[o2_ptr_ok_def] >> strip_tac >>
     qpat_x_assum `!inst. MEM inst (fn_insts f) ==> inst.inst_opcode <> BUMP /\ _` (qspec_then `j` mp_tac) >> simp[]) >>
  irule pre_fmp_syntax_ok_intro >> gen_tac >> strip_tac >>
  `~is_terminator i.inst_opcode` by
    (strip_tac >> drule terminator_opcode_cases >> strip_tac >>
     gvs[pre_fmp_opcode_def] >> metis_tac[]) >>
  `MEM i (fn_insts f)` by metis_tac[] >>
  `i.inst_opcode = SETFMP` by metis_tac[pre_fmp_syntax_ok_opcode] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >> simp[] >>
  qexists_tac `alloc` >> simp[] >>
  `?bb. MEM bb g.fn_blocks /\ MEM i bb.bb_instructions` by
    (qpat_assum `MEM i (fn_insts g)` mp_tac >> simp[NoAsms, fn_insts_def, MEM_fn_insts_blocks_iff]) >>
  pop_assum strip_assume_tac >>
  `fn_reachable g bb.bb_label` by metis_tac[all_reachable_def] >>
  `def_on_all_paths g bb (SOME i) v` by
    (`fn_defs_reach_uses g` by metis_tac[wf_ssa_defs_reach_uses] >>
     qpat_x_assum `fn_defs_reach_uses g` (qspecl_then [`bb`, `i`] mp_tac o REWRITE_RULE [fn_defs_reach_uses_def]) >> simp[]) >>
  drule_all def_on_all_paths_first_witness >> strip_tac >>
  `MEM di (fn_insts g)` by metis_tac[mem_fn_insts_intro] >>
  mp_tac (Q.INST [`i` |-> `di`, `f` |-> `f`] simplify_cfg_reachable_inst_origin) >>
  impl_tac >- metis_tac[] >>
  BETA_TAC >> strip_tac >> rename1 `MEM src (fn_insts (reachable_fn f))` >>
  `~is_terminator di.inst_opcode` by
    (strip_tac >>
     `inst_wf di` by metis_tac[fn_inst_wf_fn_insts, EVERY_MEM] >>
     drule_all_then assume_tac terminator_no_outputs >> fs[]) >>
  `MEM v src.inst_outputs` by gvs[] >>
  drule reachable_fn_insts_mem >> strip_tac >>
  rename1 `src = reachable_inst f lbl orig` >>
  `orig = alloc` by
    (qpat_x_assum `FILTER _ (fn_insts f) = [alloc]`
       (mp_tac o Q.AP_TERM `MEM orig`) >> fs[MEM_FILTER, reachable_inst_fields]) >>
  `di = alloc` by gvs[reachable_inst_fields] >>
  `ALL_DISTINCT (fn_insts g)` by
    metis_tac[wf_function_def, fn_inst_ids_distinct_all_distinct, ALL_DISTINCT_MAP] >>
  `ssa_form g` by fs[wf_ssa_def] >>
  `set (FILTER (\d. MEM v d.inst_outputs) (fn_insts g)) = {alloc}` by
    (simp[EXTENSION, MEM_FILTER] >> gen_tac >> eq_tac >> strip_tac >> gvs[] >>
     metis_tac[ssa_unique_output, MEM]) >>
  metis_tac[LIST_TO_SET_SING, FILTER_ALL_DISTINCT]
QED

Triviality scfg_phi_ptr_from_agreement:
  g = simplify_cfg_fn f /\ wf_function f /\ fn_inst_wf g /\
  phi_ptr_ok P f /\ fn_pv P g SUBSET fn_pv P f /\
  fn_obs g SUBSET fn_obs f /\ pv_obs_agree P f g ==>
  phi_ptr_ok P g
Proof
  simp[phi_ptr_ok_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `MEM i bb.bb_instructions` >>
  `MEM i (fn_insts g)` by metis_tac[mem_fn_insts_intro] >>
  conj_tac
  >- (`inst_wf i` by metis_tac[fn_inst_wf_fn_insts, EVERY_MEM] >>
      `phi_well_formed i.inst_operands` by gvs[inst_wf_def] >>
      metis_tac[origin_phi_operand_shape]) >>
  `v IN fn_pv P f` by metis_tac[SUBSET_DEF] >>
  strip_tac >> gen_tac >> strip_tac >>
  rename1 `MEM (Var u) i.inst_operands` >>
  `?j. MEM j (fn_insts f) /\ j.inst_opcode = PHI /\
       i.inst_outputs = j.inst_outputs /\ ^var_subset i j` by
    (irule scfg_phi_source >> simp[] >> metis_tac[mem_fn_insts_intro]) >>
  pop_assum (strip_assume_tac o BETA_RULE) >>
  `?oldbb. MEM oldbb f.fn_blocks /\ MEM j oldbb.bb_instructions` by
    (qpat_assum `MEM j (fn_insts f)` mp_tac >>
     simp[NoAsms, fn_insts_def, MEM_fn_insts_blocks_iff]) >>
  pop_assum strip_assume_tac >>
  `u IN fn_obs g` by metis_tac[fn_obs_output_operand] >>
  qpat_x_assum `!bb inst. MEM bb f.fn_blocks /\ _ ==> _`
    (qspecl_then [`oldbb`, `j`] mp_tac) >>
  simp[] >> metis_tac[SUBSET_DEF, pv_obs_agree_def]
QED

Theorem simplify_cfg_ptr_carry:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
  scfg_phi_safe fn /\ scfg_jnz_condition_ok fn /\ ssa_weak fn /\
  first_block_no_phi fn /\ o2_ptr_ok P fn ==>
  wf_ssa (simplify_cfg_fn fn) /\
  o2_ptr_ok P (simplify_cfg_fn fn) /\
  o2_ptr_ok P (reachable_fn (simplify_cfg_fn fn)) /\
  (\fn'.
    !v. v IN fn_obs fn' ==> (v IN fn_pv P fn' <=> v IN fn_pv P fn))
    (simplify_cfg_fn fn)
Proof
  BETA_TAC >> strip_tac >>
  qabbrev_tac `g = simplify_cfg_fn fn` >> qabbrev_tac `r = reachable_fn fn` >>
  `wf_ssa g` by metis_tac[simplify_cfg_fn_ssa_invariant_jnz] >>
  `all_reachable g` by metis_tac[simplify_cfg_establishes_all_reachable] >>
  `reachable_fn g = g` by metis_tac[mssa_reachable_fn_identity] >>
  `ssa_form fn /\ fn_defs_reach_uses fn /\ fn_phis_cover_preds fn` by fs[ssa_weak_def] >>
  `wf_function g /\ fn_inst_wf g` by
    (`scfg_reachuses_inv fn` by simp[scfg_reachuses_inv_def] >>
     mp_tac (Q.SPECL [`LENGTH fn.fn_blocks`, `fn`] simplify_cfg_iter_reachuses_inv) >>
     simp[GSYM simplify_cfg_fn_with_labels_def, GSYM simplify_cfg_fn_def,
          Abbr `g`, scfg_reachuses_inv_def]) >>
  `phi_ptr_ok P fn` by fs[o2_ptr_ok_def] >>
  `ptr_defs_ok P fn` by metis_tac[scfg_ptr_defs_ssa] >>
  `pv_obs_agree P fn g` by
    (simp[pv_obs_agree_def] >> rpt strip_tac >>
     `v IN fn_obs r /\ (v IN fn_pv P g <=> v IN fn_pv P r)` by
       metis_tac[simplify_cfg_reachable_pv_obs_agree] >>
     metis_tac[reachable_pv_obs_agree]) >>
  `fn_obs g SUBSET fn_obs fn` by
    (mp_tac (Q.INST [`f` |-> `fn`] simplify_cfg_reachable_obs) >>
     simp[Abbr `g`, SUBSET_DEF, IN_DEF] >> metis_tac[reachable_observation]) >>
  `ptr_roots P g = ptr_roots P r /\ alloca_roots g = alloca_roots r /\
    !roots. FINITE roots ==> pointer_derived_vars g roots = pointer_derived_vars r roots` by
    (irule simplify_cfg_reachable_pointer_graph >> metis_tac[]) >>
  `fn_pv P g SUBSET fn_pv P fn` by
    (`fn_pv P g = fn_pv P r` by
       (simp[fn_pv_def] >> metis_tac[FINITE_ptr_roots]) >>
     metis_tac[reachable_pv_subset]) >>
  `!i. MEM i (fn_insts g) /\ is_terminator i.inst_opcode ==>
       i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP /\
       ptr_use_o2_ok P (fn_pv P g) i` by
    (mp_tac (Q.INST [`f` |-> `fn`, `pv` |-> `fn_pv P g`, `P` |-> `P`]
       scfg_control_ptr_use_from_weak) >> simp[EVERY_MEM] >> metis_tac[]) >>
  simp[GSYM pv_obs_agree_def] >>
  qpat_assum `o2_ptr_ok P fn` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  simp[o2_ptr_ok_def] >> rpt conj_tac
  >- (mp_tac (Q.INST [`func` |-> `fn`] simplify_cfg_fn_metadata) >>
      simp[fn_static_input_eq_def])
  >- (gen_tac >> strip_tac >> Cases_on `is_terminator inst.inst_opcode`
      >- (drule_all terminator_opcode_cases >> strip_tac >> gvs[] >> metis_tac[]) >>
      Cases_on `inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI`
      >- gvs[ptr_use_o2_ok_def, is_pointer_preserving_op_def] >>
      Cases_on `inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = []`
      >- gvs[ptr_use_o2_ok_def] >>
      `MEM inst (fn_insts fn)` by (irule scfg_data_source >> simp[] >> metis_tac[]) >>
      qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` (qspec_then `inst` mp_tac) >>
      simp[] >> strip_tac >> simp[]
      >- (mp_tac (Q.INST [`f` |-> `fn`, `g` |-> `g`, `P` |-> `P`, `j` |-> `inst`]
            scfg_ptr_setfmp_weak) >> simp[] >> metis_tac[]) >>
      conj_tac >- metis_tac[SUBSET_DEF] >>
      irule scfg_ptr_use_observed >> qexists_tac `fn_pv P fn` >> simp[] >>
      gen_tac >> strip_tac >>
      `v IN fn_obs g` by
        (simp[IN_DEF] >> irule (CONJUNCT1 fn_obs_rules) >> qexists_tac `inst` >> fs[DE_MORGAN_THM]) >>
      metis_tac[pv_obs_agree_def])
  >- (qpat_x_assum `affine_pointer_ops fn (ptr_roots P fn)` mp_tac >>
      qpat_assum `ptr_roots P g = ptr_roots P r`
        (fn th => PURE_REWRITE_TAC [affine_pointer_ops_def, LET_THM, GSYM th, GSYM fn_pv_def]) >>
      BETA_TAC >> strip_tac >>
      rpt gen_tac >> strip_tac >>
      `MEM inst (fn_insts fn)` by
        (irule scfg_data_source >> simp[is_terminator_def] >>
         metis_tac[mem_fn_insts_intro]) >>
      `?src. MEM src fn.fn_blocks /\ MEM inst src.bb_instructions` by
        (qpat_assum `MEM inst (fn_insts fn)` mp_tac >>
         simp[NoAsms, fn_insts_def, MEM_fn_insts_blocks_iff]) >>
      pop_assum strip_assume_tac >>
      qpat_x_assum `!bb inst op1 op2. MEM bb fn.fn_blocks /\ _ ==> _`
        (qspecl_then [`src`, `inst`, `op1`, `op2`] mp_tac) >>
      impl_tac >- metis_tac[] >> simp[] >>
      qpat_assum `fn_pv P g SUBSET fn_pv P fn`
        (fn th => POP_ASSUM_LIST (K ALL_TAC) >> mp_tac th) >>
      PURE_REWRITE_TAC [SUBSET_DEF] >>
      rpt strip_tac >> metis_tac[])
  >- (irule scfg_phi_ptr_from_agreement >> metis_tac[]) >>
  rpt strip_tac >>
  `pointer_derived_vars g (alloca_roots g) SUBSET pointer_derived_vars fn (alloca_roots fn)` by
    (simp[FINITE_alloca_roots, Abbr `r`] >> irule reachable_pointer_derived_subset >>
     simp[FINITE_alloca_roots, reachable_ptr_root_subsets]) >>
  `pointer_derived_vars g (ptr_roots P g DIFF alloca_roots g) SUBSET
    pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)` by
    (`FINITE (ptr_roots P r DIFF alloca_roots r)` by simp[FINITE_DIFF, FINITE_ptr_roots] >>
     simp[Abbr `r`] >> irule reachable_pointer_derived_subset >>
     simp[FINITE_DIFF, FINITE_ptr_roots, scfg_reachable_nonalloca_roots]) >>
  `MEM inst (fn_insts fn)` by
    (irule scfg_data_source >> simp[] >>
     conj_tac >- (strip_tac >> drule terminator_opcode_cases >> strip_tac >> gvs[mem_write_ops_def]) >>
     rpt strip_tac >> gvs[mem_write_ops_def]) >>
  metis_tac[SUBSET_DEF]
QED
