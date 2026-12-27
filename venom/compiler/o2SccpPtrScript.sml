Theory o2SccpPtr
Ancestors
  o2PtrRow o2PtrRowBase sccpDefs sccpConvergence sccpCorrectnessProofs sccpWeakSsa
  dfAnalyzeDefs dfAnalyzeProofs dfOverwriteProofs worklistDefs worklistWfProofs
  venomInst venomWf venomWfProps venomFnInstsProofs venomState venomExecProps
  passSharedDefs passTransform pointerConfinedDefs ptrDiscipline
  o1ContractMakeSsaPtrOk allocaRemapSSA basePtrConvergenceOrbit words
  memLocDefs fmpRestoreCheck venomExecSemantics unitShapeDefs
  finite_map pred_set list indexedLists
  ptrStaticDiscipline
Libs
  pairLib

Overload sccp_rewrite[local] = ``\fn bb idx inst.
  if (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_executable
  then sccp_inst (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_vals inst
  else inst``

Theorem ssa_form_ptr_def_ok[local]:
  ssa_form fn /\ MEM inst (fn_insts fn) /\ MEM v inst.inst_outputs /\
  v IN fn_pv P fn ==>
  inst.inst_opcode = ALLOCA \/
  ((inst.inst_opcode = DALLOCA \/
    (inst.inst_opcode = PARAM /\
     ?idx. inst.inst_operands = [Lit idx] /\ w2n idx IN P fn.fn_name)) /\
   v NOTIN alloca_roots fn) \/
  (is_pointer_preserving_op inst.inst_opcode /\
   ?u. MEM (Var u) inst.inst_operands /\ u IN fn_pv P fn)
Proof
  strip_tac >>
  `!i. MEM i (fn_insts fn) /\ inst_output i = SOME v ==> i = inst` by
    metis_tac[inst_output_member, ssa_unique_output] >>
  Cases_on `v IN alloca_roots fn`
  >- (fs[alloca_roots_def] >> res_tac >> gvs[]) >>
  `v IN ptr_roots P fn \/ is_pointer_preserving_op inst.inst_opcode /\
    ?u. MEM (Var u) inst.inst_operands /\ u IN fn_pv P fn` by
    metis_tac[mssa_derived_definition, mssa_ptr_roots_finite, fn_pv_def] >>
  pop_assum mp_tac >> simp[ptr_roots_def] >>
  rpt strip_tac >> res_tac >> gvs[] >> metis_tac[]
QED

Triviality ssa_form_implies_ptr_defs_ok:
  ssa_form fn ==> ptr_defs_ok P fn
Proof
  rw[ptr_defs_ok_def] >> drule_all ssa_form_ptr_def_ok >> simp[]
QED

Definition sccp_nonconstant_def[local]:
  sccp_nonconstant vars lat <=>
    !v. v IN vars ==>
      const_lookup lat.sl_vals v = CL_Top \/ const_lookup lat.sl_vals v = CL_Bottom
End

Triviality sccp_nonconstant_bottom[simp]:
  sccp_nonconstant vars (sccp_bottom with sl_executable := b) /\
  sccp_nonconstant vars sccp_bottom
Proof
  simp[sccp_nonconstant_def, sccp_bottom_def, const_lookup_def]
QED

Triviality sccp_nonconstant_join:
  sccp_nonconstant vars a /\ sccp_nonconstant vars b ==>
  sccp_nonconstant vars (sccp_join a b)
Proof
  simp[sccp_nonconstant_def, const_lookup_sccp_join] >>
  rpt strip_tac >>
  res_tac >> simp[const_meet_def]
QED

Triviality sccp_nonconstant_update:
  sccp_nonconstant vars lat /\
  (out IN vars ==> value = CL_Top \/ value = CL_Bottom) ==>
  sccp_nonconstant vars (lat with sl_vals := lat.sl_vals |+ (out,value))
Proof
  simp[sccp_nonconstant_def] >>
  rpt strip_tac >> Cases_on `out = v` >>
  gvs[const_lookup_def, FLOOKUP_UPDATE] >> metis_tac[]
QED

Triviality sccp_nonconstant_bottom_updates:
  !outs lat. sccp_nonconstant vars lat ==>
    sccp_nonconstant vars
      (lat with sl_vals := FOLDL (\m v. m |+ (v,CL_Bottom)) lat.sl_vals outs)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum (qspec_then `lat with sl_vals := lat.sl_vals |+ (h,CL_Bottom)` mp_tac) >>
  simp[] >> impl_tac >> simp[sccp_nonconstant_update]
QED

Triviality const_eval_ops_constant_inputs:
  !ops values ws.
    const_eval_ops values ops = EvalConsts ws ==>
    !op. MEM op ops ==> ?w. const_eval_operand values op = CL_Const w
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `const_eval_operand values h` >> simp[const_eval_ops_def] >>
  Cases_on `const_eval_ops values ops` >> gvs[] >> metis_tac[]
QED

Triviality sccp_try_fold_nonconstant_operand:
  MEM (Var v) ops /\ (!w. const_lookup values v <> CL_Const w) ==>
  const_try_fold opc values ops = CL_Top \/
  const_try_fold opc values ops = CL_Bottom
Proof
  strip_tac >>
  Cases_on `const_eval_ops values ops` >> simp[const_try_fold_def] >>
  drule const_eval_ops_constant_inputs >>
  disch_then (qspec_then `Var v` mp_tac) >> simp[const_eval_operand_def]
QED

Triviality sccp_pointer_def_source:
  ptr_defs_ok P fn /\ MEM inst (fn_insts fn) /\ MEM out inst.inst_outputs /\
  out IN fn_pv P fn /\ out IN fn_obs fn ==>
  inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
  inst.inst_opcode = PARAM \/
  (is_pointer_preserving_op inst.inst_opcode /\
   ?v. MEM (Var v) inst.inst_operands /\ v IN fn_pv P fn /\ v IN fn_obs fn)
Proof
  rw[ptr_defs_ok_def] >>
  qpat_x_assum `!i v. _ ==> _` (qspecl_then [`inst`, `out`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
  metis_tac[fn_obs_output_operand]
QED

Triviality sccp_transfer_pointer_nonconstant:
  o2_ptr_ok P fn /\ ptr_defs_ok P fn /\ fn_inst_wf fn /\ MEM inst (fn_insts fn) /\
  sccp_nonconstant (fn_pv P fn INTER fn_obs fn) lat ==>
  sccp_nonconstant (fn_pv P fn INTER fn_obs fn) (sccp_transfer_inst fn inst lat)
Proof
  strip_tac >>
  simp[sccp_transfer_inst_def] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >- fs[sccp_nonconstant_def] >>
  IF_CASES_TAC >> simp[] >>
  IF_CASES_TAC
  >- (
    `inst_wf inst` by metis_tac[fn_inst_wf_def, venomFnInstsProofsTheory.fn_insts_mem_block] >>
    gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
    irule sccp_nonconstant_update >> simp[] >> strip_tac >>
    rename1 `inst.inst_outputs = [out]` >>
    `MEM out inst.inst_outputs` by simp[] >>
    drule_all sccp_pointer_def_source >>
    simp[is_pointer_preserving_op_def] >>
    rw[] >> fs[sccp_nonconstant_def, const_eval_operand_def])
  >> Cases_on `inst.inst_outputs` >> gvs[] >>
  Cases_on `t`
  >- (
    simp[] >> IF_CASES_TAC >> simp[sccp_nonconstant_update] >>
    irule sccp_nonconstant_update >> simp[] >> strip_tac >>
    rename1 `inst.inst_outputs = [out]` >>
    `MEM out inst.inst_outputs` by simp[] >>
    drule_all sccp_pointer_def_source >>
    simp[is_sccp_foldable_def, is_pointer_preserving_op_def] >>
    strip_tac >> gvs[is_sccp_foldable_def] >>
    irule sccp_try_fold_nonconstant_operand >>
    rename1 `MEM (Var source) inst.inst_operands` >>
    qexists_tac `source` >> fs[sccp_nonconstant_def] >> res_tac >> simp[]) >>
  qpat_x_assum `inst.inst_outputs = _` (fn th => mp_tac
    (Q.INST [`vars` |-> `fn_pv P fn INTER fn_obs fn`]
      (Q.SPECL [`inst.inst_outputs`, `lat`] sccp_nonconstant_bottom_updates)) >>
    simp[th])
QED

Triviality sccp_wf_phi_operand:
  !ops lbl value. phi_well_formed ops /\ MEM (lbl,value) (sccp_phi_pairs ops) ==>
    ?v. value = Var v /\ MEM (Var v) ops
Proof
  ho_match_mp_tac phi_pairs_ind >>
  rw[sccp_phi_pairs_def, phi_well_formed_def] >> gvs[] >> metis_tac[]
QED

Triviality sccp_phi_pointer_nonconstant:
  o2_ptr_ok P fn /\ ptr_defs_ok P fn /\ fn_inst_wf fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI /\
  sccp_eval_phi_for_edge src lat.sl_vals inst = SOME (out,value) /\
  sccp_nonconstant (fn_pv P fn INTER fn_obs fn) lat /\
  out IN fn_pv P fn /\ out IN fn_obs fn ==>
  value = CL_Top \/ value = CL_Bottom
Proof
  strip_tac >>
  `MEM inst (fn_insts fn)` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  `MEM out inst.inst_outputs` by metis_tac[sccp_eval_phi_output_bound] >>
  drule_all sccp_pointer_def_source >>
  simp[is_pointer_preserving_op_def] >> strip_tac >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def] >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute, sccp_eval_phi_for_edge_def, AllCaseEqs()] >>
  imp_res_tac FIND_MEM >>
  drule_all sccp_wf_phi_operand >> strip_tac >> gvs[const_eval_operand_def] >>
  rename1 `const_lookup lat.sl_vals input = CL_Top \/ _` >>
  `phi_ptr_ok P fn` by fs[o2_ptr_ok_def] >>
  `input IN fn_pv P fn` by
    (qpat_x_assum `phi_ptr_ok P fn`
       (mp_tac o Q.SPECL [`bb`, `inst`] o REWRITE_RULE [phi_ptr_ok_def]) >>
     simp[] >> metis_tac[]) >>
  `input IN fn_obs fn` by
    (irule fn_obs_output_operand >> qexistsl_tac [`inst`, `out`] >> simp[]) >>
  fs[sccp_nonconstant_def] >> res_tac
QED

Triviality sccp_edge_pointers_nonconstant:
  o2_ptr_ok P fn /\ ptr_defs_ok P fn /\ fn_inst_wf fn /\
  sccp_nonconstant (fn_pv P fn INTER fn_obs fn) lat ==>
  sccp_nonconstant (fn_pv P fn INTER fn_obs fn)
    (sccp_edge_transfer fn src dst lat)
Proof
  strip_tac >> simp[sccp_edge_transfer_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `lookup_block dst fn.fn_blocks` >> simp[sccp_eval_phis_for_edge_def]
  >- fs[sccp_nonconstant_def] >>
  rename1 `lookup_block dst fn.fn_blocks = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `!insts init.
    EVERY (\inst. MEM inst bb.bb_instructions) insts /\
    sccp_nonconstant (fn_pv P fn INTER fn_obs fn) init ==>
    sccp_nonconstant (fn_pv P fn INTER fn_obs fn)
      (sccp_eval_phis_for_edge src lat.sl_vals insts init)` by
    (Induct >> simp[sccp_eval_phis_for_edge_def] >>
     rpt strip_tac >> fs[sccp_eval_phis_for_edge_def] >> first_x_assum irule >> simp[] >>
     IF_CASES_TAC >> simp[] >>
     Cases_on `sccp_eval_phi_for_edge src lat.sl_vals h` >> simp[] >>
     PairCases_on `x` >> simp[] >>
     irule sccp_nonconstant_update >> simp[] >>
     metis_tac[sccp_phi_pointer_nonconstant]) >>
  fs[sccp_eval_phis_for_edge_def] >> first_x_assum irule >>
  fs[EVERY_MEM, sccp_nonconstant_def]
QED

Triviality sccp_join_fold_nonconstant:
  !l init. sccp_nonconstant vars init /\ EVERY (sccp_nonconstant vars) l ==>
    sccp_nonconstant vars (FOLDL sccp_join init l)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[sccp_nonconstant_join]
QED

Triviality sccp_joined_pointers_nonconstant:
  o2_ptr_ok P fn /\ ptr_defs_ok P fn /\ fn_inst_wf fn /\
  (!lbl. sccp_nonconstant (fn_pv P fn INTER fn_obs fn)
           (df_boundary sccp_bottom st lbl)) ==>
  sccp_nonconstant (fn_pv P fn INTER fn_obs fn) (sccp_joined fn st lbl)
Proof
  strip_tac >>
  qabbrev_tac `edges = MAP (\nbr. sccp_edge_transfer fn nbr lbl
      (df_boundary sccp_bottom st nbr)) (cfg_preds_of
      (cfg_analyze fn) lbl)` >>
  `EVERY (sccp_nonconstant (fn_pv P fn INTER fn_obs fn)) edges` by
    simp[Abbr `edges`, EVERY_MAP, EVERY_MEM, sccp_edge_pointers_nonconstant] >>
  simp[sccp_joined_def] >>
  qpat_x_assum `Abbrev (edges = _)`
    (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `sccp_nonconstant (fn_pv P fn INTER fn_obs fn)
    (case edges of [] => sccp_bottom | _ => FOLDL sccp_join sccp_bottom edges)` by
    (Cases_on `edges` >> fs[] >> irule sccp_join_fold_nonconstant >> simp[sccp_nonconstant_join]) >>
  Cases_on `fn_entry_label fn` >> simp[] >>
  IF_CASES_TAC >> simp[sccp_nonconstant_join]
QED

Triviality sccp_fold_pointers_nonconstant:
  o2_ptr_ok P fn /\ ptr_defs_ok P fn /\ fn_inst_wf fn /\
  sccp_nonconstant (fn_pv P fn INTER fn_obs fn) incoming /\
  df_fold_block Forward (sccp_transfer_inst fn) lbl
    (case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
    incoming = (outgoing,inst_map) ==>
  sccp_nonconstant (fn_pv P fn INTER fn_obs fn) outgoing /\
  !k lat. FLOOKUP inst_map k = SOME lat ==>
    sccp_nonconstant (fn_pv P fn INTER fn_obs fn) lat
Proof
  strip_tac >>
  drule df_fold_block_forward_invariant >>
  disch_then (qspec_then `sccp_nonconstant (fn_pv P fn INTER fn_obs fn)` mp_tac) >>
  simp[] >> impl_tac >- (
    Cases_on `lookup_block lbl fn.fn_blocks` >> simp[] >>
    rpt strip_tac >> irule sccp_transfer_pointer_nonconstant >>
    simp[] >> metis_tac[lookup_block_MEM, venomFnInstsProofsTheory.MEM_fn_insts]) >>
  simp[]
QED

Definition sccp_boundary_nonconstant_def[local]:
  sccp_boundary_nonconstant vars st <=>
    !lbl. sccp_nonconstant vars (df_boundary sccp_bottom st lbl)
End

Triviality sccp_process_pointers_nonconstant:
  o2_ptr_ok P fn /\ ptr_defs_ok P fn /\ fn_inst_wf fn /\
  sccp_boundary_nonconstant (fn_pv P fn INTER fn_obs fn) st ==>
  sccp_boundary_nonconstant (fn_pv P fn INTER fn_obs fn)
    (df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
      sccp_edge_transfer fn
      (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T))
        (fn_entry_label fn))
      (cfg_analyze fn) fn.fn_blocks lbl st)
Proof
  strip_tac >>
  simp[sccp_process_eq] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  `sccp_nonconstant (fn_pv P fn INTER fn_obs fn) (sccp_joined fn st lbl)` by
    metis_tac[sccp_joined_pointers_nonconstant, sccp_boundary_nonconstant_def] >>
  drule_all sccp_fold_pointers_nonconstant >> strip_tac >>
  gvs[sccp_boundary_nonconstant_def, df_boundary_def, FLOOKUP_UPDATE] >>
  gen_tac >> IF_CASES_TAC >> simp[] >>
  metis_tac[sccp_nonconstant_join, df_boundary_def]
QED

Triviality sccp_worklist_pointers_nonconstant:
  wf_function fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\ fn_inst_wf fn ==>
  !st. st = SND (WHILE (\p. FST p <> []) (sccp_worklist_step fn)
    ((case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]),
     init_df_state sccp_bottom (fn_labels fn))) ==>
  sccp_boundary_nonconstant (fn_pv P fn INTER fn_obs fn) st /\ st.ds_inst = FEMPTY
Proof
  strip_tac >>
  qabbrev_tac `queue = case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]` >>
  qabbrev_tac `initial = init_df_state sccp_bottom (fn_labels fn)` >>
  qabbrev_tac `changed =
    \lbl old new. df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl` >>
  qabbrev_tac `process = df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
    sccp_edge_transfer fn
    (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks` >>
  qabbrev_tac `deps = cfg_succs_of (cfg_analyze fn)` >>
  qabbrev_tac `result = wl_iterate changed process deps queue initial` >>
  `(?n. FST (FUNPOW (wl_step changed process deps) n (queue,initial)) = []) /\
   (SND result).ds_inst = FEMPTY /\
   WHILE (\p. FST p <> []) (sccp_worklist_step fn) (queue,initial) = result` by
    (mp_tac (Q.SPECL [`fn`, `process`, `queue`, `initial`, `result`]
       sccp_worklist_converges) >>
     simp[Abbr `result`, Abbr `process`, Abbr `changed`, Abbr `deps`,
          Abbr `queue`, Abbr `initial`]) >>
  `sccp_boundary_nonconstant (fn_pv P fn INTER fn_obs fn) (SND result)` by
    (qunabbrev_tac `result` >>
     qspecl_then [`changed`, `process`, `deps`, `queue`, `initial`,
       `\p. sccp_boundary_nonconstant (fn_pv P fn INTER fn_obs fn) (SND p)`]
       mp_tac wl_iterate_exit_invariant >>
     impl_tac
     >- (BETA_TAC >> rpt conj_tac
         >- (qexists_tac `n` >> first_assum ACCEPT_TAC)
         >- simp[Abbr `initial`, sccp_boundary_nonconstant_def, df_init_boundary] >>
         qx_gen_tac `work` >> PairCases_on `work` >> Cases_on `work0` >>
         simp[wl_step_def] >> strip_tac >> IF_CASES_TAC >>
         simp[Abbr `process`, sccp_process_pointers_nonconstant]) >>
     simp[]) >>
  simp[]
QED

Triviality sccp_populate_pointers_nonconstant:
  o2_ptr_ok P fn /\ ptr_defs_ok P fn /\ fn_inst_wf fn /\
  sccp_boundary_nonconstant (fn_pv P fn INTER fn_obs fn) st ==>
  !lbls acc. (!k lat. FLOOKUP acc k = SOME lat ==>
    sccp_nonconstant (fn_pv P fn INTER fn_obs fn) lat) ==>
  !k lat. FLOOKUP
    (FOLDL (\a lbl.
      FUNION (SND (df_fold_block Forward (sccp_transfer_inst fn) lbl
        (case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
        (sccp_joined fn st lbl))) a) acc lbls) k = SOME lat ==>
    sccp_nonconstant (fn_pv P fn INTER fn_obs fn) lat
Proof
  strip_tac >> Induct_on `lbls` >> simp[] >> rpt strip_tac >>
  qabbrev_tac `next = FUNION
    (SND (df_fold_block Forward (sccp_transfer_inst fn) h
      (case lookup_block h fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
      (sccp_joined fn st h))) acc` >>
  `!key value. FLOOKUP next key = SOME value ==>
    sccp_nonconstant (fn_pv P fn INTER fn_obs fn) value` by
    (simp[Abbr `next`, FLOOKUP_FUNION, AllCaseEqs()] >>
     rpt strip_tac >> res_tac >>
     Cases_on `df_fold_block Forward (sccp_transfer_inst fn) h
       (case lookup_block h fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
       (sccp_joined fn st h)` >> gvs[] >>
     `sccp_nonconstant (fn_pv P fn INTER fn_obs fn) (sccp_joined fn st h)` by
       metis_tac[sccp_joined_pointers_nonconstant, sccp_boundary_nonconstant_def] >>
     drule_all sccp_fold_pointers_nonconstant >> metis_tac[]) >>
  metis_tac[]
QED

Theorem sccp_observed_pointer_not_constant:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  v IN fn_pv P fn /\ v IN fn_obs fn ==>
  const_lookup (df_at sccp_bottom (sccp_df_analyze fn) lbl idx).sl_vals v = CL_Top \/
  const_lookup (df_at sccp_bottom (sccp_df_analyze fn) lbl idx).sl_vals v = CL_Bottom
Proof
  strip_tac >>
  simp[sccp_analysis_worklist, df_at_def, populate_inst_ds_inst, sccp_joined_eq] >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >>
  qmatch_goalsub_abbrev_tac `FOLDL _ st.ds_inst _` >>
  `sccp_boundary_nonconstant (fn_pv P fn INTER fn_obs fn) st /\ st.ds_inst = FEMPTY` by
    (irule sccp_worklist_pointers_nonconstant >> simp[Abbr `st`]) >>
  qmatch_goalsub_abbrev_tac `FLOOKUP inst_map (lbl,idx)` >>
  Cases_on `FLOOKUP inst_map (lbl,idx)` >> simp[const_lookup_def, sccp_bottom_def] >>
  `sccp_nonconstant (fn_pv P fn INTER fn_obs fn) x` by
    (irule sccp_populate_pointers_nonconstant >> simp[] >>
     qexistsl_tac [`FEMPTY`, `(lbl,idx)`, `fn_labels fn`, `st`] >>
     simp[] >>
     qpat_x_assum `FLOOKUP inst_map _ = SOME x` mp_tac >>
     simp[Abbr `inst_map`] >>
     qpat_x_assum `st.ds_inst = FEMPTY` (fn th => REWRITE_TAC [th])) >>
  fs[sccp_nonconstant_def, const_lookup_def] >> res_tac
QED

Triviality sccp_inst_image:
  sccp_function fn = SOME fn' ==>
  (!i'. MEM i' (fn_insts fn') <=> ?bb idx.
    MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
    i' = sccp_rewrite fn bb idx (EL idx bb.bb_instructions)) /\
  (!i. MEM i (fn_insts fn) <=> ?bb idx.
    MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
    i = EL idx bb.bb_instructions)
Proof
  strip_tac >> drule sccp_block_image >> strip_tac >>
  asm_simp_tac std_ss [fn_insts_def, fn_insts_blocks_flat, MAP_MAP_o, combinTheory.o_DEF] >>
  simp[MEM_FLAT, MEM_MAP, MEM_MAPi, PULL_EXISTS] >>
  metis_tac[MEM_EL]
QED

Triviality sccp_rewrite_vars:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  MEM inst (fn_insts fn) /\ inst' = sccp_rewrite fn bb idx inst ==>
  (!v. MEM (Var v) inst'.inst_operands ==> MEM (Var v) inst.inst_operands) /\
  (is_pointer_preserving_op inst.inst_opcode ==>
    inst'.inst_opcode = inst.inst_opcode /\
    !v. v IN fn_pv P fn /\ v IN fn_obs fn /\ MEM (Var v) inst.inst_operands ==>
      MEM (Var v) inst'.inst_operands) /\
  (is_pointer_preserving_op inst'.inst_opcode ==> inst'.inst_opcode = inst.inst_opcode) /\
  ((inst'.inst_opcode = PHI \/ inst.inst_opcode = PHI) ==> inst' = inst) /\
  ((inst.inst_opcode = ALLOCA \/ inst.inst_opcode = PARAM \/
    inst'.inst_opcode = ALLOCA \/ inst'.inst_opcode = PARAM) ==> inst' = inst) /\
  (inst'.inst_opcode = DALLOCA <=> inst.inst_opcode = DALLOCA) /\
  inst'.inst_outputs = inst.inst_outputs
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `inst` |-> `inst`,
                   `bb` |-> `bb`, `idx` |-> `idx`] sccp_rewrite_form) >>
  simp[] >> strip_tac >> gvs[mk_nop_inst_def, is_pointer_preserving_op_def] >>
  simp[MEM_MAP, const_subst_var_preimage] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      mp_tac (Q.INST [`lbl` |-> `bb.bb_label`, `idx` |-> `idx`]
        sccp_observed_pointer_not_constant) >> simp[] >> rw[] >> gvs[]) >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  strip_tac >> gvs[inst_wf_def, const_subst_op_def, instruction_component_equality]
QED

Triviality sccp_inst_images_both:
  sccp_function fn = SOME fn' ==>
  (!i'. MEM i' (fn_insts fn') ==> ?bb idx i.
     MEM i (fn_insts fn) /\ i' = sccp_rewrite fn bb idx i) /\
  (!i. MEM i (fn_insts fn) ==> ?bb idx i'.
     MEM i' (fn_insts fn') /\ i' = sccp_rewrite fn bb idx i)
Proof
  strip_tac >> drule sccp_inst_image >> metis_tac[]
QED

Triviality sccp_observed_subset:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' ==>
  fn_obs fn' SUBSET fn_obs fn
Proof
  strip_tac >>
  `!i'. MEM i' (fn_insts fn') ==> ?i.
     MEM i (fn_insts fn) /\
     (!v. MEM (Var v) i'.inst_operands ==> MEM (Var v) i.inst_operands) /\
     (i'.inst_opcode <> ASSIGN /\ i'.inst_opcode <> PHI /\
      (?v. MEM (Var v) i'.inst_operands) ==>
      i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI) /\
     (i'.inst_opcode = ASSIGN \/ i'.inst_opcode = PHI ==>
      i'.inst_opcode = i.inst_opcode) /\
     (i'.inst_opcode = DALLOCA ==> i.inst_opcode = DALLOCA) /\
     i'.inst_outputs = i.inst_outputs` by
    (gen_tac >> strip_tac >>
     drule sccp_inst_images_both >> strip_tac >>
     first_x_assum drule >> strip_tac >>
     drule_all sccp_rewrite_vars >> strip_tac >>
     goal_assum (drule_at Any) >> simp[] >>
     metis_tac[is_pointer_preserving_op_def]) >>
  `!f v. fn_obs f v ==> f = fn' ==> fn_obs fn v` by
    (ho_match_mp_tac fn_obs_ind >> rpt strip_tac >> gvs[] >>
     first_x_assum drule >> strip_tac >> metis_tac[fn_obs_rules]) >>
  fs[SUBSET_DEF, IN_DEF]
QED

Triviality sccp_alloca_roots:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' ==>
  alloca_roots fn' = alloca_roots fn
Proof
  strip_tac >> drule sccp_inst_images_both >> strip_tac >>
  simp[EXTENSION, alloca_roots_def] >> rpt gen_tac >> eq_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule_all sccp_rewrite_vars >> metis_tac[]
QED

Triviality sccp_ptr_roots:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' ==>
  ptr_roots P fn' = ptr_roots P fn
Proof
  strip_tac >> drule_all sccp_alloca_roots >> strip_tac >>
  drule sccp_inst_images_both >> strip_tac >>
  `fn'.fn_name = fn.fn_name` by metis_tac[sccp_function_fn_name] >>
  simp[ptr_roots_def] >>
  `(!v. (?i'. MEM i' (fn_insts fn') /\ i'.inst_opcode = DALLOCA /\
                inst_output i' = SOME v) <=>
         (?i. MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\
                inst_output i = SOME v)) /\
    (!v. (?i' j. MEM i' (fn_insts fn') /\ i'.inst_opcode = PARAM /\
          i'.inst_operands = [Lit j] /\ w2n j IN P fn.fn_name /\ inst_output i' = SOME v) <=>
         (?i j. MEM i (fn_insts fn) /\ i.inst_opcode = PARAM /\
          i.inst_operands = [Lit j] /\ w2n j IN P fn.fn_name /\ inst_output i = SOME v))` by
    (rpt conj_tac >> gen_tac >> eq_tac >> strip_tac >>
     first_x_assum drule >> strip_tac >>
     drule_all sccp_rewrite_vars >>
     rpt strip_tac >> metis_tac[inst_output_def]) >>
  fs[EXTENSION] >> metis_tac[]
QED

Triviality sccp_derived_subset:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' /\ FINITE roots ==>
  pointer_derived_vars fn' roots SUBSET pointer_derived_vars fn roots
Proof
  strip_tac >> irule mssa_derived_least >> simp[SUBSET_DEF, mssa_derived_initial] >>
  rpt strip_tac >> drule sccp_inst_images_both >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule_all sccp_rewrite_vars >> strip_tac >>
  irule mssa_derived_closed >> goal_assum (drule_at Any) >>
  goal_assum (drule_at Any) >> fs[] >> metis_tac[]
QED

Triviality sccp_derived_observed:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' /\
  v IN fn_obs fn /\ v IN fn_pv P fn ==>
  v IN fn_pv P fn'
Proof
  strip_tac >> drule_all sccp_ptr_roots >> strip_tac >>
  `pointer_derived_vars fn (ptr_roots P fn) SUBSET
    (fn_pv P fn INTER {v | v IN fn_obs fn ==> v IN fn_pv P fn'})` suffices_by
    fs[SUBSET_DEF, fn_pv_def] >>
  irule mssa_derived_least >>
  simp[mssa_ptr_roots_finite, SUBSET_DEF, fn_pv_def, mssa_derived_initial] >>
  rpt gen_tac >> strip_tac >> rename1 `MEM vout inst.inst_outputs` >>
  conj_tac
  >- (irule mssa_derived_closed >> goal_assum (drule_at Any) >>
      goal_assum (drule_at Any) >> simp[]) >>
  strip_tac >>
  `u IN fn_obs fn` by metis_tac[fn_obs_output_operand] >>
  drule sccp_inst_images_both >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `sccp_rewrite fn bb idx inst = sccp_rewrite fn bb idx inst` by simp[] >>
  drule_all sccp_rewrite_vars >> strip_tac >>
  irule mssa_derived_closed >> qexistsl_tac [`sccp_rewrite fn bb idx inst`, `u`] >>
  fs[fn_pv_def] >> metis_tac[]
QED

Triviality sccp_pv_obs_agree:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' ==>
  pv_obs_agree P fn fn'
Proof
  strip_tac >> drule_all sccp_ptr_roots >> strip_tac >>
  drule_all sccp_observed_subset >> strip_tac >>
  simp[pv_obs_agree_def] >> rpt strip_tac >> eq_tac
  >- metis_tac[sccp_derived_subset, SUBSET_DEF, fn_pv_def, mssa_ptr_roots_finite]
  >> metis_tac[sccp_derived_observed, SUBSET_DEF]
QED

Triviality sccp_pv_subset:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' ==>
  fn_pv P fn' SUBSET fn_pv P fn
Proof
  strip_tac >> drule_all sccp_ptr_roots >>
  simp[fn_pv_def] >> metis_tac[sccp_derived_subset, mssa_ptr_roots_finite]
QED

Triviality sccp_phi_members:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' /\ inst.inst_opcode = PHI ==>
  (MEM inst (fn_insts fn') <=> MEM inst (fn_insts fn))
Proof
  strip_tac >> drule sccp_inst_images_both >> strip_tac >>
  eq_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
  drule_all sccp_rewrite_vars >> metis_tac[]
QED

Triviality sccp_phi_ptr_ok:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' ==>
  phi_ptr_ok P fn'
Proof
  strip_tac >>
  `phi_ptr_ok P fn` by fs[o2_ptr_ok_def] >>
  drule_all sccp_pv_obs_agree >> strip_tac >>
  drule_all sccp_pv_subset >> strip_tac >>
  drule_all sccp_observed_subset >> strip_tac >>
  rw[phi_ptr_ok_def] >>
  `MEM inst (fn_insts fn')` by metis_tac[MEM_fn_insts] >>
  `MEM inst (fn_insts fn)` by metis_tac[sccp_phi_members] >>
  drule fn_insts_mem_block >> strip_tac >>
  qpat_x_assum `phi_ptr_ok P fn`
    (mp_tac o Q.SPECL [`bb'`,`inst`] o REWRITE_RULE [phi_ptr_ok_def]) >>
  impl_tac >- metis_tac[SUBSET_DEF] >>
  strip_tac >> res_tac >>
  fs[pv_obs_agree_def, SUBSET_DEF] >>
  metis_tac[fn_obs_output_operand]
QED

Triviality sccp_filter_var:
  const_subst_op vals (Var v) = Var v ==>
  FILTER ($= (Var v)) (MAP (const_subst_op vals) ops) = FILTER ($= (Var v)) ops
Proof
  strip_tac >> Induct_on `ops` >>
  simp[const_subst_var_preimage] >>
  metis_tac[const_subst_var_preimage]
QED

Triviality sccp_ptr_addr_only:
  inst_wf inst /\ const_subst_op vals (Var v) = Var v /\ ptr_addr_only v inst ==>
  ptr_addr_only v (inst with inst_operands := MAP (const_subst_op vals) inst.inst_operands)
Proof
  strip_tac >>
  drule mem_read_address_map >> disch_then (qspec_then `const_subst_op vals` assume_tac) >>
  drule mem_write_address_map >> disch_then (qspec_then `const_subst_op vals` assume_tac) >>
  drule (Q.INST [`ops` |-> `inst.inst_operands`] sccp_filter_var) >>
  strip_tac >> gvs[ptr_addr_only_def] >>
  Cases_on `mem_read_ops (inst with inst_operands := MAP (const_subst_op vals) inst.inst_operands)` >>
  Cases_on `mem_write_ops (inst with inst_operands := MAP (const_subst_op vals) inst.inst_operands)` >>
  gvs[] >> metis_tac[]
QED

Triviality sccp_ptr_use_map:
  inst_wf inst /\ ptr_use_o2_ok P pv inst /\
  pv' SUBSET pv /\
  (!v. MEM (Var v) inst.inst_operands /\ v IN pv ==>
       v IN pv' /\ const_subst_op vals (Var v) = Var v) ==>
  ptr_use_o2_ok P pv' (inst with inst_operands := MAP (const_subst_op vals) inst.inst_operands)
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (
    fs[ptr_use_o2_ok_def] >>
    gvs[decode_invoke_def, AllCaseEqs(), const_subst_op_def] >>
    rpt strip_tac >>
    first_x_assum irule >> simp[] >>
    gvs[EL_MAP, const_subst_var_preimage, SUBSET_DEF]) >>
  simp[ptr_use_o2_ok_def, MEM_MAP, const_subst_var_preimage, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  `v IN pv` by fs[SUBSET_DEF] >>
  `~((inst.inst_opcode = LT \/ inst.inst_opcode = GT) /\
     ?u w. inst.inst_operands = [Var u; Var w] /\ u IN pv /\ w IN pv)` by
    (strip_tac >> gvs[] >> res_tac >> gvs[]) >>
  irule sccp_ptr_addr_only >>
  simp[const_subst_var_preimage] >> fs[ptr_use_o2_ok_def]
QED

Triviality sccp_inst_ptr_use:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' /\ MEM inst (fn_insts fn) /\
  ptr_use_o2_ok P (fn_pv P fn) inst /\ inst' = sccp_rewrite fn bb idx inst ==>
  ptr_use_o2_ok P (fn_pv P fn') inst'
Proof
  strip_tac >>
  drule_all sccp_pv_subset >> strip_tac >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  `!v. MEM (Var v) inst.inst_operands /\ v IN fn_pv P fn /\
       inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI ==>
       v IN fn_pv P fn' /\ const_subst_op
          (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_vals (Var v) = Var v` by
    (gen_tac >> strip_tac >>
     `v IN fn_obs fn` by metis_tac[fn_obs_rules, IN_DEF] >>
     conj_tac >- metis_tac[sccp_derived_observed] >>
     simp[const_subst_var_preimage] >>
     mp_tac (Q.INST [`lbl` |-> `bb.bb_label`, `idx` |-> `idx`]
       sccp_observed_pointer_not_constant) >> simp[] >> rw[] >> gvs[]) >>
  Cases_on `inst.inst_opcode = ASSIGN` >-
    (drule_all sccp_rewrite_vars >>
     simp[ptr_use_o2_ok_def, is_pointer_preserving_op_def]) >>
  Cases_on `inst.inst_opcode = PHI` >-
    (drule_all sccp_rewrite_vars >>
     simp[ptr_use_o2_ok_def, is_pointer_preserving_op_def]) >>
  mp_tac (Q.INST [`inst` |-> `inst`, `fn` |-> `fn`,
                    `bb` |-> `bb`, `idx` |-> `idx`] sccp_rewrite_form) >>
  simp[] >> strip_tac >> gvs[mk_nop_inst_def]
  >- (
    `const_subst_op FEMPTY = I` by
      (simp[FUN_EQ_THM] >> Cases >> simp[const_subst_op_def, const_lookup_def]) >>
    mp_tac (Q.INST [`vals` |-> `FEMPTY`, `pv` |-> `fn_pv P fn`,
      `pv'` |-> `fn_pv P fn'`, `inst` |-> `inst`, `P` |-> `P`]
      sccp_ptr_use_map) >>
    simp[const_subst_op_def, const_lookup_def, instruction_component_equality] >>
    metis_tac[])
  >- (irule sccp_ptr_use_map >> simp[] >> qexists_tac `fn_pv P fn` >> simp[]) >>
  gvs[ptr_use_o2_ok_def]
QED

Triviality pre_fmp_syntax_point:
  pre_fmp_syntax_ok fn /\ MEM i (fn_insts fn) /\ ~pre_fmp_opcode i.inst_opcode ==>
  i.inst_opcode = SETFMP /\ i.inst_outputs = [] /\ ?v a.
    i.inst_operands = [Var v] /\
    FILTER (\d. MEM v d.inst_outputs) (fn_insts fn) = [a] /\
    a.inst_opcode = DALLOCA /\ a.inst_outputs = [v]
Proof
  rw[pre_fmp_syntax_ok_def, EVERY_MEM] >>
  first_x_assum drule >> simp[] >>
  rpt (CASE_TAC >> gvs[]) >> metis_tac[]
QED

Triviality sccp_setfmp_unchanged:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  pre_fmp_syntax_ok fn /\ MEM inst (fn_insts fn) /\ inst.inst_opcode = SETFMP ==>
  sccp_rewrite fn bb idx inst = inst
Proof
  strip_tac >>
  `~pre_fmp_opcode inst.inst_opcode` by simp[pre_fmp_opcode_def] >>
  drule_all pre_fmp_syntax_point >> strip_tac >>
  rename1 `inst.inst_operands = [Var v]` >>
  `MEM a (fn_insts fn)` by
    (qpat_x_assum `FILTER _ _ = [a]`
      (mp_tac o AP_TERM (Term `MEM (a:instruction)`)) >> simp[MEM_FILTER]) >>
  `v IN fn_pv P fn` by
    (simp[fn_pv_def] >> irule mssa_derived_initial >>
     simp[mssa_ptr_roots_finite] >> simp[ptr_roots_def] >>
     disj1_tac >> disj2_tac >> qexists_tac `a` >> simp[inst_output_def]) >>
  `v IN fn_obs fn` by (simp[IN_DEF] >> irule (cj 1 fn_obs_rules) >> qexists_tac `inst` >> simp[]) >>
  mp_tac (Q.INST [`lbl` |-> `bb.bb_label`, `idx` |-> `idx`]
     sccp_observed_pointer_not_constant) >>
  simp[] >> strip_tac >>
  simp[sccp_inst_def, const_subst_op_def] >>
  IF_CASES_TAC >> simp[instruction_component_equality]
QED

Triviality sccp_filter_output_length:
  fn_inst_wf fn /\ sccp_function fn = SOME fn' ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn')) =
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))
Proof
  strip_tac >> drule_all sccp_outputs_map >>
  disch_then (mp_tac o AP_TERM (Term `\outs:string list list.
    LENGTH (FILTER (MEM v) outs)`)) >>
  `!is. FILTER (MEM v) (MAP (\i:instruction. i.inst_outputs) is) =
     MAP (\i. i.inst_outputs) (FILTER (\i. MEM v i.inst_outputs) is)` by
    (Induct >> simp[] >> gen_tac >> IF_CASES_TAC >> simp[]) >>
  simp[]
QED

Triviality sccp_dalloca_output:
  fn_inst_wf fn /\ MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA ==>
  (sccp_rewrite fn bb idx inst).inst_opcode = DALLOCA /\
  (sccp_rewrite fn bb idx inst).inst_outputs = inst.inst_outputs
Proof
  strip_tac >> mp_tac (Q.INST [`inst` |-> `inst`,
    `bb` |-> `bb`, `idx` |-> `idx`] sccp_rewrite_form) >> simp[] >>
  strip_tac >> gvs[]
QED

Triviality sccp_pre_fmp_syntax:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  pre_fmp_syntax_ok fn /\ sccp_function fn = SOME fn' ==> pre_fmp_syntax_ok fn'
Proof
  strip_tac >>
  simp[pre_fmp_syntax_ok_def, EVERY_MEM] >> rpt strip_tac >>
  drule sccp_inst_images_both >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `bb` |-> `bb`, `idx` |-> `idx`]
    sccp_rewrite_form) >>
  gvs[] >>
  Cases_on `pre_fmp_opcode i.inst_opcode`
  >- (strip_tac >> gvs[pre_fmp_opcode_def, mk_nop_inst_def]) >>
  drule_all pre_fmp_syntax_point >> strip_tac >>
  `sccp_rewrite fn bb idx i = i` by metis_tac[sccp_setfmp_unchanged] >>
  gvs[] >>
  `MEM a (fn_insts fn)` by
    (qpat_x_assum `FILTER _ _ = [a]`
      (mp_tac o AP_TERM (Term `MEM (a:instruction)`)) >> simp[MEM_FILTER]) >>
  `?b. MEM b (fn_insts fn') /\ b.inst_opcode = DALLOCA /\ b.inst_outputs = [v]` by
    metis_tac[sccp_dalloca_output] >>
  `LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn')) = 1` by
    (mp_tac (Q.INST [`v` |-> `v`] sccp_filter_output_length) >> simp[]) >>
  `MEM b (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn'))` by simp[MEM_FILTER] >>
  Cases_on `FILTER (\d. MEM v d.inst_outputs) (fn_insts fn')` >>
  gvs[LENGTH_EQ_NUM_compute]
QED

Triviality sccp_affine:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' ==> affine_pointer_ops fn' (ptr_roots P fn')
Proof
  strip_tac >> drule_all sccp_pv_subset >> strip_tac >>
  `affine_pointer_ops fn (ptr_roots P fn)` by fs[o2_ptr_ok_def] >>
  gvs[affine_pointer_ops_def, GSYM fn_pv_def] >>
  rpt gen_tac >> strip_tac >>
  `MEM inst (fn_insts fn')` by metis_tac[MEM_fn_insts] >>
  drule sccp_inst_images_both >> strip_tac >> first_x_assum drule >> strip_tac >>
  `?ob. MEM ob fn.fn_blocks /\ MEM i ob.bb_instructions` by metis_tac[fn_insts_mem_block] >>
  mp_tac (Q.INST [`inst` |-> `i`, `bb` |-> `bb'`, `idx` |-> `idx`]
     sccp_rewrite_form) >>
  simp[] >> strip_tac >> gvs[mk_nop_inst_def, MAP_EQ_CONS] >>
  gvs[const_subst_var_preimage, SUBSET_DEF] >> metis_tac[]
QED

Triviality sccp_write_origins:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ptr_defs_ok P fn /\
  sccp_function fn = SOME fn' /\
  MEM i' (fn_insts fn') /\ mem_write_ops i' = SOME ops' /\ ops'.iao_ofst = Var v ==>
  ~(v IN pointer_derived_vars fn' (alloca_roots fn') /\
    v IN pointer_derived_vars fn' (ptr_roots P fn' DIFF alloca_roots fn'))
Proof
  strip_tac >> drule_all sccp_ptr_roots >> strip_tac >>
  drule_all sccp_alloca_roots >> strip_tac >>
  `!i ops v. MEM i (fn_insts fn) /\ mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v ==>
    ~(v IN pointer_derived_vars fn (alloca_roots fn) /\
      v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn))` by (fs[o2_ptr_ok_def] >> metis_tac[]) >>
  `FINITE (alloca_roots fn) /\ FINITE (ptr_roots P fn DIFF alloca_roots fn)` by
    (simp[mssa_nonalloca_roots_finite] >>
     irule SUBSET_FINITE >> qexists_tac `ptr_roots P fn` >>
     simp[ptr_roots_def, SUBSET_DEF, mssa_ptr_roots_finite] >>
     metis_tac[mssa_ptr_roots_finite, ptr_roots_def]) >>
  `?i ops. MEM i (fn_insts fn) /\ mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v` by
    (drule sccp_inst_images_both >> strip_tac >> first_x_assum drule >> strip_tac >>
     `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
     mp_tac (Q.INST [`inst` |-> `i`, `bb` |-> `bb`, `idx` |-> `idx`]
        sccp_rewrite_form) >>
     simp[] >> strip_tac >> gvs[]
     >- metis_tac[]
     >- (
       mp_tac (Q.INST [`inst` |-> `i`, `f` |-> `const_subst_op
         (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_vals`]
         mem_write_address_map) >>
       simp[] >> Cases_on `mem_write_ops i` >>
       gvs[const_subst_var_preimage] >> metis_tac[]) >>
     gvs[mem_write_ops_def, mk_nop_inst_def]) >>
  fs[] >> metis_tac[sccp_derived_subset, SUBSET_DEF]
QED

Theorem sccp_ptr_carry:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ o2_ptr_ok P fn /\
  sccp_function fn = SOME fn' ==>
  o2_ptr_ok P fn' /\ pv_obs_agree P fn fn' /\ ssa_weak fn'
Proof
  strip_tac >>
  `ptr_defs_ok P fn` by metis_tac[wf_ssa_def, ssa_form_implies_ptr_defs_ok] >>
  drule_all sccp_ssa_weak >> strip_tac >>
  drule_all sccp_pv_obs_agree >> strip_tac >>
  drule_all sccp_pv_subset >> strip_tac >>
  drule_all sccp_affine >> strip_tac >>
  drule_all sccp_phi_ptr_ok >> strip_tac >>
  simp[o2_ptr_ok_def] >> rpt conj_tac
  >- (qpat_x_assum `sccp_function fn = SOME fn'` mp_tac >>
      rw[sccp_function_def, AllCaseEqs(), analysis_function_transform_def,
         function_map_transform_def] >> fs[o2_ptr_ok_def])
  >- (gen_tac >> strip_tac >>
      drule sccp_inst_images_both >> strip_tac >> first_x_assum drule >> strip_tac >>
      `i.inst_opcode <> BUMP /\
       ((i.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn) \/
        i.inst_opcode <> MEMTOP /\ i.inst_opcode <> DRET /\ i.inst_opcode <> GETFMP /\
        i.inst_opcode <> SETFMP /\ i.inst_opcode <> RETFMP /\ i.inst_opcode <> FMP_PARAM /\
        ((i.inst_opcode = ISTORE \/ i.inst_opcode = ILOAD) ==>
         !v. MEM (Var v) i.inst_operands ==> v NOTIN fn_pv P fn) /\
        ptr_use_o2_ok P (fn_pv P fn) i)` by (fs[o2_ptr_ok_def] >> metis_tac[]) >>
      Cases_on `i.inst_opcode = SETFMP`
      >- (gvs[] >>
          `sccp_rewrite fn bb idx i = i` by metis_tac[sccp_setfmp_unchanged] >>
          simp[] >> metis_tac[sccp_pre_fmp_syntax]) >>
      gvs[] >>
      `ptr_use_o2_ok P (fn_pv P fn') (sccp_rewrite fn bb idx i)` by
        metis_tac[sccp_inst_ptr_use] >>
      mp_tac (Q.INST [`inst` |-> `i`, `bb` |-> `bb`, `idx` |-> `idx`]
           sccp_rewrite_form) >>
      simp[] >> strip_tac >> gvs[mk_nop_inst_def, MEM_MAP,
        const_subst_var_preimage, PULL_EXISTS, SUBSET_DEF] >>
      metis_tac[]) >>
  metis_tac[sccp_write_origins]
QED
