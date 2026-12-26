Theory o2ReachablePtr
Ancestors
  o2PtrRowBase ptrDiscipline unitShapeDefs venomWf venomWfProps
  o1ContractMakeSsaPtrOk functionInlinerSiteShape o1LowerDloadClosure
  pointerConfinedDefs venomExecProofs venomInst list pred_set rich_list words

Triviality reachable_ptr_writer:
  fn_inst_wf fn /\ ptr_defs_ok P fn /\ phi_ptr_ok P fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM inst bb.bb_instructions /\ MEM v inst.inst_outputs /\
  v IN fn_pv P fn /\ v IN fn_obs (reachable_fn fn) ==>
  v IN fn_pv P (reachable_fn fn) \/
  (inst.inst_opcode <> PHI /\ is_pointer_preserving_op inst.inst_opcode /\
   ?u. MEM (Var u) inst.inst_operands /\ u IN fn_pv P fn) \/
  (inst.inst_opcode = PHI /\
   !u. MEM (Var u) inst.inst_operands ==> u IN fn_pv P fn)
Proof
  strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `v IN fn_obs fn` by metis_tac[reachable_observation, IN_DEF] >>
  qpat_x_assum `ptr_defs_ok _ _` mp_tac >>
  simp[ptr_defs_ok_def] >>
  disch_then (qspecl_then [`inst`, `v`] mp_tac) >> simp[] >>
  disch_then (DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 ASSUME_TAC strip_assume_tac))
  >- (disj1_tac >> irule (REWRITE_RULE [SUBSET_DEF] ptr_roots_subset_fn_pv) >>
      irule reachable_seed_from_inst >> simp[] >> qexistsl_tac [`bb`, `inst`] >> simp[])
  >- (disj1_tac >> irule (REWRITE_RULE [SUBSET_DEF] ptr_roots_subset_fn_pv) >>
      irule reachable_seed_from_inst >> simp[] >> qexistsl_tac [`bb`, `inst`] >> fs[] >>
      metis_tac[]) >>
  Cases_on `inst.inst_opcode = PHI` >> simp[] >-
    (disj2_tac >> fs[phi_ptr_ok_def] >> metis_tac[IN_DEF]) >>
  metis_tac[]
QED


Triviality reachable_ptr_on_path:
  wf_function fn /\ fn_inst_wf fn /\ ptr_defs_ok P fn /\ fn_defs_reach_uses fn /\
  fn_phis_cover_preds fn /\ first_block_no_phi fn /\ phi_ptr_ok P fn ==>
  !n j path bb v.
    LENGTH path = n /\ inline_da_entry_path fn path bb.bb_label /\
    MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
    MEM v (EL j bb.bb_instructions).inst_outputs /\
    v IN fn_pv P fn /\ v IN fn_obs (reachable_fn fn) ==>
    v IN fn_pv P (reachable_fn fn)
Proof
  strip_tac >> ho_match_mp_tac inline_path_writer_induct >>
  map_every qx_gen_tac [ `n`, `j` ] >> strip_tac >> rpt strip_tac >>
  `MEM (EL j bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  `fn_reachable fn bb.bb_label` by metis_tac[inline_retpc_entry_path_reachable] >>
  drule_all reachable_ptr_writer >> strip_tac >> simp[] >-
    ( `u IN fn_obs (reachable_fn fn)` by
       (irule reachable_observed_operand >>
        qexistsl_tac [ `bb`, `EL j bb.bb_instructions`, `v` ] >>
        simp[reachable_inst_fields]) >>
     `u IN fn_pv P (reachable_fn fn)` by
       (drule_all inline_da_source_use >> strip_tac
        >- (drule_all inline_retpc_past_writer >> strip_tac >>
            rename1 `MEM u (EL di db.bb_instructions).inst_outputs` >>
            qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH pre` mp_tac) >>
            impl_tac >- decide_tac >>
            disch_then (qspecl_then [`di`, `pre`, `db`, `u`] mp_tac) >> simp[]) >>
        fs[inline_da_local_def] >>
        qpat_x_assum `!k. k < j ==> _` (qspec_then `i` mp_tac) >> simp[] >>
        disch_then (qspecl_then [`path`, `bb`, `u`] mp_tac) >> simp[]) >>
     irule reachable_ptr_propagate >>
     qexistsl_tac [ `bb`, `EL j bb.bb_instructions`, `u` ] >>
     simp[reachable_inst_fields]) >>
  fs[inline_da_entry_path_def] >>
  Cases_on `path` using SNOC_CASES >- gvs[] >>
  rename1 `SNOC last prefix` >> Cases_on `prefix = []` >-
    (qpat_x_assum `!k. k < j ==> _` kall_tac >>
     qpat_x_assum `!m. m < n ==> _` kall_tac >> gvs[] >>
     metis_tac[reachable_entry_nonphi]) >>
  gvs[SNOC_APPEND, HD_APPEND_NOT_NIL, LAST_APPEND] >>
  drule_all mssa_phi_earlier_def >> strip_tac >>
  `u IN fn_pv P fn` by metis_tac[cfgNormBaseTheory.phi_pairs_mem_var] >>
  drule_all mssa_path_last_edge >> strip_tac >>
  `fn_reachable fn (LAST prefix)` by
    (irule inline_retpc_entry_path_reachable >>
     qexists_tac `prefix` >> simp[inline_da_entry_path_def]) >>
  `phi_well_formed (EL j bb.bb_instructions).inst_operands` by
    metis_tac[fn_inst_wf_def, cfgNormBaseTheory.inst_wf_phi_well_formed] >>
  `MEM (Var u) (reachable_inst fn bb.bb_label (EL j bb.bb_instructions)).inst_operands` by
    metis_tac[reachable_phi_operand, reachable_pred_membership] >>
  `u IN fn_obs (reachable_fn fn)` by metis_tac[reachable_observed_operand] >>
  `u IN fn_pv P (reachable_fn fn)` by
    (qpat_x_assum `!m. m < SUC (LENGTH prefix) ==> _` (qspec_then `LENGTH pre` mp_tac) >>
     impl_tac >- fs[] >>
     disch_then (qspecl_then [ `di`, `pre`, `db`, `u` ] mp_tac) >>
     simp[inline_da_entry_path_def]) >>
  irule reachable_ptr_propagate >>
  qexistsl_tac [ `bb`, `EL j bb.bb_instructions`, `u` ] >>
  simp[is_pointer_preserving_op_def]
QED

Triviality reachable_ptr_available:
  wf_function fn /\ fn_inst_wf fn /\ ptr_defs_ok P fn /\ fn_defs_reach_uses fn /\
  fn_phis_cover_preds fn /\ first_block_no_phi fn /\ phi_ptr_ok P fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  def_on_all_paths fn bb point v /\ v IN fn_pv P fn /\ v IN fn_obs (reachable_fn fn) ==>
  v IN fn_pv P (reachable_fn fn)
Proof
  strip_tac >> qpat_x_assum `fn_reachable _ _` mp_tac >>
  simp[fn_reachable_def] >> strip_tac >>
  drule rtc_to_fn_path >> strip_tac >>
  `fn_entry_label fn = SOME (HD path)` by simp[] >>
  drule_all mssa_def_on_path >> strip_tac
  >- (irule reachable_ptr_on_path >> simp[] >>
      qexistsl_tac [ `db`, `di`, `pre` ] >> simp[inline_da_entry_path_def]) >>
  irule reachable_ptr_on_path >> simp[] >>
  qexistsl_tac [ `bb`, `i`, `path` ] >> simp[inline_da_entry_path_def]
QED

Theorem reachable_pv_obs_agree:
  wf_function fn /\ fn_inst_wf fn /\ ptr_defs_ok P fn /\ phi_ptr_ok P fn /\
  fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\ first_block_no_phi fn /\
  v IN fn_obs (reachable_fn fn) ==>
  (v IN fn_pv P (reachable_fn fn) <=> v IN fn_pv P fn)
Proof
  strip_tac >> eq_tac >- metis_tac[reachable_pv_subset, SUBSET_DEF] >>
  strip_tac >>
  `fn_obs (reachable_fn fn) v` by fs[IN_DEF] >>
  pop_assum (strip_assume_tac o ONCE_REWRITE_RULE [fn_obs_cases]) >>
  gvs[MEM_reachable_fn_insts, PULL_EXISTS, reachable_inst_fields] >-
    (irule reachable_ptr_available >> simp[] >>
     qexistsl_tac [ `bb`, `SOME i` ] >>
     metis_tac[fn_defs_reach_uses_def, reachable_inst_fields]) >-
    (irule (REWRITE_RULE [SUBSET_DEF] ptr_roots_subset_fn_pv) >>
     metis_tac[reachable_seed_from_inst]) >>
  Cases_on `i.inst_opcode = PHI` >> gvs[] >-
    (irule reachable_ptr_available >> simp[] >>
     qexistsl_tac [`bb`, `SOME i`] >> simp[] >>
     qpat_x_assum `fn_defs_reach_uses fn`
       (qspecl_then [`bb`, `i`] mp_tac o REWRITE_RULE [fn_defs_reach_uses_def]) >>
     simp[]) >>
  `phi_well_formed i.inst_operands` by
    metis_tac[fn_inst_wf_def, cfgNormBaseTheory.inst_wf_phi_well_formed] >>
  fs[reachable_phi_operand, reachable_pred_membership] >> rename1 `fn_cfg_edge fn pred bb.bb_label` >>
  `?pb. MEM pb fn.fn_blocks /\ pb.bb_label = pred` by
    (fs[fn_cfg_edge_def] >> metis_tac[]) >>
  irule reachable_ptr_available >> simp[] >>
  qexistsl_tac [`pb`, `NONE`] >> simp[] >>
  qpat_x_assum `fn_defs_reach_uses fn`
    (qspecl_then [`bb`, `i`] mp_tac o REWRITE_RULE [fn_defs_reach_uses_def]) >>
  simp[] >> metis_tac[]
QED

Theorem no_ptr_eq_reachable:
  no_ptr_eq P fn ==> no_ptr_eq P (reachable_fn fn)
Proof
  simp[no_ptr_eq_def] >> strip_tac >> rpt strip_tac >>
  `MEM inst (fn_insts fn)` by (irule reachable_fn_insts_nonphi >> simp[]) >>
  metis_tac[reachable_pv_subset, SUBSET_DEF]
QED
