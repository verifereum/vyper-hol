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

Theorem scfg_subst_label_ptr_use_o2[local]:
  is_terminator i.inst_opcode /\ ptr_use_o2_ok P pv i ==>
  ptr_use_o2_ok P pv (subst_label_inst a b i)
Proof
  strip_tac >>
  `!ops v. FILTER ($= (Var v)) (MAP (subst_label_op a b) ops) =
           FILTER ($= (Var v)) ops` by
    (Induct >> simp[] >> gen_tac >>
     Cases_on `h = Var v` >> simp[subst_label_op_def] >>
     metis_tac[subst_label_op_var]) >>
  `!ops v. MEM (Var v) (MAP (subst_label_op a b) ops) <=> MEM (Var v) ops` by
    (simp[MEM_MAP] >> metis_tac[subst_label_op_var]) >>
  Cases_on `i.inst_opcode` >> fs[is_terminator_def] >>
  gvs[ptr_use_o2_ok_def, subst_label_inst_def, is_pointer_preserving_op_def,
      ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def] >>
  Cases_on `i.inst_operands` >> gvs[] >>
  Cases_on `t` >> gvs[] >> Cases_on `t'` >> gvs[subst_label_op_var] >>
  metis_tac[]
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
  rpt gen_tac >> Cases_on `canon_jnz_inst i = i` >> simp[] >>
  drule canon_jnz_inst_changed >> strip_tac >> simp[] >>
  strip_tac >>
  qpat_x_assum `is_terminator _ ==> _` mp_tac >>
  gvs[is_terminator_def, ptr_use_o2_ok_def, ptr_addr_only_def,
      is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >> metis_tac[]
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
