Theory o2SimplifyCfgPtr
Ancestors
  o2PtrRow o1PassContract ptrDiscipline unitShapeDefs venomWf venomWeakSsaDefs
  simplifyCfgDefs simplifyCfgPhiRepair simplifyCfgWfssa
  o1LowerDloadClosure lowerDloadPtrStatic pointerConfinedDefs allocaRemapSSA
  functionInlinerSiteShape o1ContractMakeSsaPtrOk simplifyCfgDataflow
  venomExecProofs venomInst list pred_set rich_list words

(* Statements for the pointer carry through reachability and PHI repair.
   The final conjunct of simplify_cfg_ptr_carry uses the unchanged body
   of pv_obs_agree at 6db893aef2, applied to the SimplifyCFG output. *)
Triviality reachable_pv_subset:
  fn_pv P (reachable_fn fn) SUBSET fn_pv P fn
Proof
  `(reachable_fn fn).fn_name = fn.fn_name` by simp[reachable_fn_def] >>
  `!i. MEM i (fn_insts (reachable_fn fn)) /\
       (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM) ==>
       MEM i (fn_insts fn)` by
    (rpt strip_tac >> irule reachable_fn_insts_nonphi >> simp[]) >>
  `ptr_roots P (reachable_fn fn) SUBSET ptr_roots P fn` by
    (simp[ptr_roots_def, alloca_roots_def, SUBSET_DEF] >> metis_tac[]) >>
  ONCE_REWRITE_TAC[fn_pv_def] >>
  irule pointer_derived_vars_least >> simp[FINITE_ptr_roots] >>
  reverse conj_tac >-
    (irule SUBSET_TRANS >> qexists_tac `ptr_roots P fn` >>
     simp[GSYM fn_pv_def, ptr_roots_subset_fn_pv]) >>
  rpt strip_tac >> drule reachable_fn_insts_mem >> strip_tac >>
  irule pointer_derived_vars_forward >> simp[FINITE_ptr_roots] >>
  qexistsl_tac [`i`, `u`] >> metis_tac[reachable_inst_fields]
QED

Triviality reachable_observation:
  !g v. fn_obs g v ==> !fn. g = reachable_fn fn ==> fn_obs fn v
Proof
  ho_match_mp_tac fn_obs_ind >> rpt strip_tac >> gvs[] >>
  drule reachable_fn_insts_mem >> strip_tac >>
  metis_tac[fn_obs_rules, reachable_inst_fields]
QED

Triviality reachable_phi_input:
  inst.inst_opcode = PHI /\ phi_well_formed inst.inst_operands ==>
  (MEM (Var u) (reachable_inst fn lbl inst).inst_operands <=>
   ?pred. fn_reachable fn pred /\ fn_cfg_edge fn pred lbl /\
          MEM (pred,u) (phi_pairs inst.inst_operands))
Proof
  `!pred. MEM pred (reachable_preds fn lbl) <=>
     fn_reachable fn pred /\ fn_cfg_edge fn pred lbl` by
    (simp[reachable_preds_def, MEM_FILTER, MEM_MAP, fn_cfg_edge_def] >> metis_tac[]) >>
  simp[reachable_inst_def, inline_retpc_reachable_phi_operands, CONJ_ASSOC]
QED

Triviality reachable_ptr_writer:
  ssa_form fn /\ phi_ptr_ok P fn /\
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
  `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = inst` by
    metis_tac[ssa_unique_output, mem_fn_insts_intro] >>
  `v IN ptr_roots P fn \/
   ?i u. MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\
         is_pointer_preserving_op i.inst_opcode /\ MEM (Var u) i.inst_operands /\
         u IN fn_pv P fn` by
    (`MEM v (pointer_use_vars fn (SET_TO_LIST (ptr_roots P fn)))` by
       fs[fn_pv_def, pointer_derived_vars_def] >>
     drule allocaRemapSSATheory.pointer_use_vars_mem_char >>
     simp[MEM_SET_TO_LIST, FINITE_ptr_roots, fn_pv_def, pointer_derived_vars_def] >>
     metis_tac[mem_fn_insts_intro]) >>
  pop_assum strip_assume_tac
  >- (disj1_tac >>
      `!i. inst_output i = SOME v ==> MEM v i.inst_outputs` by
        simp[inst_output_def, AllCaseEqs()] >>
      `v IN ptr_roots P (reachable_fn fn)` suffices_by
        metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
      qpat_x_assum `v IN ptr_roots P fn` mp_tac >>
      simp[ptr_roots_def, alloca_roots_def] >> strip_tac >>
      `inst.inst_opcode <> PHI` by (res_tac >> gvs[]) >>
      `(reachable_fn fn).fn_name = fn.fn_name` by simp[reachable_fn_def] >>
      simp[ptr_roots_def, alloca_roots_def] >>
      metis_tac[reachable_fn_mem_inst]) >>
  `i = inst` by metis_tac[] >> gvs[] >>
  rename1 `is_pointer_preserving_op writer.inst_opcode` >>
  Cases_on `writer.inst_opcode = PHI` >> simp[] >-
    (disj2_tac >> fs[phi_ptr_ok_def] >>
     metis_tac[reachable_observation, IN_DEF]) >>
  metis_tac[]
QED

Triviality reachable_ptr_from_operand:
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM inst bb.bb_instructions /\ MEM v inst.inst_outputs /\
  is_pointer_preserving_op inst.inst_opcode /\
  MEM (Var u) (reachable_inst fn bb.bb_label inst).inst_operands /\
  u IN fn_pv P (reachable_fn fn) ==> v IN fn_pv P (reachable_fn fn)
Proof
  strip_tac >> irule fn_pv_forward >>
  qexistsl_tac [ `reachable_inst fn bb.bb_label inst`, `u` ] >>
  simp[reachable_inst_fields, MEM_reachable_fn_insts] >> metis_tac[]
QED

Triviality reachable_ptr_operand_observed:
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM inst bb.bb_instructions /\ MEM v inst.inst_outputs /\
  MEM (Var u) (reachable_inst fn bb.bb_label inst).inst_operands /\
  v IN fn_obs (reachable_fn fn) ==> u IN fn_obs (reachable_fn fn)
Proof
  strip_tac >> irule fn_obs_output_operand >>
  qexistsl_tac [ `reachable_inst fn bb.bb_label inst`, `v` ] >>
  simp[reachable_inst_fields, MEM_reachable_fn_insts] >> metis_tac[]
QED

Triviality reachable_ptr_on_path:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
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
       (irule reachable_ptr_operand_observed >>
        qexistsl_tac [ `bb`, `EL j bb.bb_instructions`, `v` ] >>
        simp[reachable_inst_fields]) >>
     `u IN fn_pv P (reachable_fn fn)` by
       (fs[inline_da_entry_path_def] >>
        drule_all mssa_nonphi_earlier_def >> strip_tac
        >- (qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH pre` mp_tac) >>
            impl_tac >- decide_tac >>
            disch_then (qspecl_then [ `di`, `pre`, `db`, `u` ] mp_tac) >>
            simp[inline_da_entry_path_def]) >>
        qpat_x_assum `!k. k < j ==> _` (qspec_then `i` mp_tac) >> simp[] >>
        disch_then (qspecl_then [ `path`, `bb`, `u` ] mp_tac) >>
        simp[inline_da_entry_path_def]) >>
     irule reachable_ptr_from_operand >>
     qexistsl_tac [ `bb`, `EL j bb.bb_instructions`, `u` ] >>
     simp[reachable_inst_fields]) >>
  fs[inline_da_entry_path_def] >>
  Cases_on `path` using SNOC_CASES >- gvs[] >>
  rename1 `SNOC last prefix` >> Cases_on `prefix = []` >-
    (qpat_x_assum `!k. k < j ==> _` kall_tac >>
     qpat_x_assum `!m. m < n ==> _` kall_tac >> gvs[] >>
     `bb = HD fn.fn_blocks` by
       (qpat_x_assum `fn_entry_label fn = _` mp_tac >>
        Cases_on `fn.fn_blocks` >> simp[fn_entry_label_def, entry_block_def] >>
        strip_tac >> irule same_label_same_block >> simp[] >>
        qexists_tac `fn` >> simp[] >> fs[]) >>
     qpat_x_assum `first_block_no_phi fn` mp_tac >>
     PURE_REWRITE_TAC [first_block_no_phi_def, EVERY_MEM] >>
     qpat_x_assum `bb = HD fn.fn_blocks` (SUBST1_TAC o SYM) >>
     disch_then (qspec_then `EL j bb.bb_instructions` mp_tac) >> simp[]) >>
  gvs[SNOC_APPEND, HD_APPEND_NOT_NIL, LAST_APPEND] >>
  drule_all mssa_phi_earlier_def >> strip_tac >>
  `u IN fn_pv P fn` by metis_tac[cfgNormBaseTheory.phi_pairs_mem_var] >>
  drule_all mssa_path_last_edge >> strip_tac >>
  `fn_reachable fn (LAST prefix)` by
    (irule entry_path_member_reachable >> metis_tac[LAST_MEM]) >>
  `phi_well_formed (EL j bb.bb_instructions).inst_operands` by
    metis_tac[fn_inst_wf_def, cfgNormBaseTheory.inst_wf_phi_well_formed] >>
  `MEM (Var u) (reachable_inst fn bb.bb_label (EL j bb.bb_instructions)).inst_operands` by
    metis_tac[reachable_phi_input] >>
  `u IN fn_obs (reachable_fn fn)` by metis_tac[reachable_ptr_operand_observed] >>
  `u IN fn_pv P (reachable_fn fn)` by
    (qpat_x_assum `!m. m < SUC (LENGTH prefix) ==> _` (qspec_then `LENGTH pre` mp_tac) >>
     impl_tac >- fs[] >>
     disch_then (qspecl_then [ `di`, `pre`, `db`, `u` ] mp_tac) >>
     simp[inline_da_entry_path_def]) >>
  irule reachable_ptr_from_operand >>
  qexistsl_tac [ `bb`, `EL j bb.bb_instructions`, `u` ] >>
  simp[is_pointer_preserving_op_def]
QED

Triviality reachable_ptr_available:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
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
  wf_function fn /\ fn_inst_wf fn /\ ssa_weak fn /\ first_block_no_phi fn /\
  o2_ptr_ok P fn /\ v IN fn_obs (reachable_fn fn) ==>
  (v IN fn_pv P (reachable_fn fn) <=> v IN fn_pv P fn)
Proof
  strip_tac >> eq_tac >- metis_tac[reachable_pv_subset, SUBSET_DEF] >>
  strip_tac >>
  `ssa_form fn /\ fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\ phi_ptr_ok P fn` by
    gvs[ssa_weak_def, o2_ptr_ok_def] >>
  `fn_obs (reachable_fn fn) v` by fs[IN_DEF] >>
  pop_assum (strip_assume_tac o ONCE_REWRITE_RULE [fn_obs_cases]) >>
  gvs[MEM_reachable_fn_insts, PULL_EXISTS, reachable_inst_fields] >-
    (irule reachable_ptr_available >> simp[] >>
     qexistsl_tac [ `bb`, `SOME i` ] >>
     metis_tac[fn_defs_reach_uses_def, reachable_inst_fields]) >-
    (`MEM i (fn_insts (reachable_fn fn))` by
       (irule reachable_fn_mem_inst >> simp[] >> qexists_tac `bb` >> simp[]) >>
     `inst_wf i` by metis_tac[fn_inst_wf_def] >>
     `inst_output i = SOME v` by
       gvs[inst_wf_def, inst_output_def, LENGTH_EQ_NUM_compute] >>
     irule (REWRITE_RULE [SUBSET_DEF] ptr_roots_subset_fn_pv) >>
     simp[ptr_roots_def] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = PHI` >> gvs[] >-
    (irule reachable_ptr_available >> simp[] >>
     qexistsl_tac [`bb`, `SOME i`] >> simp[] >>
     qpat_x_assum `fn_defs_reach_uses fn`
       (qspecl_then [`bb`, `i`] mp_tac o REWRITE_RULE [fn_defs_reach_uses_def]) >>
     simp[]) >>
  `phi_well_formed i.inst_operands` by
    metis_tac[fn_inst_wf_def, cfgNormBaseTheory.inst_wf_phi_well_formed] >>
  fs[reachable_phi_input] >> rename1 `fn_cfg_edge fn pred bb.bb_label` >>
  `?pb. MEM pb fn.fn_blocks /\ pb.bb_label = pred` by
    (fs[fn_cfg_edge_def] >> metis_tac[]) >>
  irule reachable_ptr_available >> simp[] >>
  qexistsl_tac [`pb`, `NONE`] >> simp[] >>
  qpat_x_assum `fn_defs_reach_uses fn`
    (qspecl_then [`bb`, `i`] mp_tac o REWRITE_RULE [fn_defs_reach_uses_def]) >>
  simp[] >> metis_tac[]
QED
