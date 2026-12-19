Theory o2ScfgDjumpSccpLattice
Ancestors
  o2ScfgDjumpInvariantDefs sccpDefs sccpConvergence sccpProofsBase sccpSound dfAnalyzeDefs
  dfAnalyzeProofs worklistProofs worklistDefs cfgAnalysisProps cfgHelpers
  cfgDefs simplifyCfgCompute cfgTransform venomInst venomWf venomWfProps venomExecProps unitLabelMapIdentity
  finite_map pred_set list option pair relation

Definition trial_class_var_def:
  trial_class_var local f v <=>
    sel_dep local f (Var v) \/ cds_short local f (Var v) \/
    cds_check local f (Var v) \/ cds_word f (Var v)
End

Definition trial_const_unknown_def:
  trial_const_unknown v <=> v = CL_Top \/ v = CL_Bottom
End

Definition trial_class_lattice_def:
  trial_class_lattice local f lat <=>
    !v. trial_class_var local f v ==>
        trial_const_unknown (const_lookup lat.sl_vals v)
End

Definition trial_class_state_reach_def:
  trial_class_state_reach local f st <=>
    (!l. reachable f l ==> trial_class_lattice local f (df_boundary sccp_bottom st l)) /\
    (!l. ~reachable f l ==> df_boundary sccp_bottom st l = sccp_bottom)
End

Theorem scfg_djmp_class_meet:
  trial_const_unknown x /\ trial_const_unknown y ==>
  trial_const_unknown (const_meet x y)
Proof
  simp[trial_const_unknown_def] >> rpt strip_tac >> simp[const_meet_def]
QED

Triviality scfg_djmp_eval_ops_unknown:
  !ops v.
    MEM (Var v) ops /\ trial_const_unknown (const_lookup vals v) ==>
    const_eval_ops vals ops = EvalTop \/ const_eval_ops vals ops = EvalBottom
Proof
  Induct >> simp[] >> rpt strip_tac
  >- gvs[const_eval_ops_def, const_eval_operand_def, trial_const_unknown_def] >>
  simp[const_eval_ops_def] >> Cases_on `const_eval_operand vals h` >> simp[] >>
  first_x_assum drule_all >> strip_tac >> gvs[]
QED

Theorem scfg_djmp_class_fold:
  MEM (Var v) ops /\ trial_const_unknown (const_lookup vals v) ==>
  trial_const_unknown (const_try_fold opc vals ops)
Proof
  strip_tac >> drule_all scfg_djmp_eval_ops_unknown >>
  strip_tac >> simp[const_try_fold_def, trial_const_unknown_def]
QED

Theorem scfg_djmp_class_bottom[simp]:
  trial_class_lattice local f sccp_bottom
Proof
  simp[trial_class_lattice_def, sccp_bottom_def, const_lookup_def, trial_const_unknown_def]
QED

Theorem scfg_djmp_class_join:
  trial_class_lattice local f a /\ trial_class_lattice local f b ==>
  trial_class_lattice local f (sccp_join a b)
Proof
  simp[trial_class_lattice_def, const_lookup_sccp_join] >>
  metis_tac[scfg_djmp_class_meet]
QED

Theorem scfg_djmp_class_join_list:
  !xs lat. trial_class_lattice local f lat /\
    EVERY (trial_class_lattice local f) xs ==>
    trial_class_lattice local f (FOLDL sccp_join lat xs)
Proof
  Induct >> simp[] >> metis_tac[scfg_djmp_class_join]
QED

Theorem scfg_djmp_class_from_unreachable:
  trial_class_state_reach local f st /\ ~reachable f src ==>
  sccp_edge_transfer f src dst (df_boundary sccp_bottom st src) = sccp_bottom
Proof
  rw[trial_class_state_reach_def] >>
  `df_boundary sccp_bottom st src = sccp_bottom` by metis_tac[] >>
  simp[sccp_edge_transfer_def, sccp_bottom_def]
QED

Triviality class_phi_output:
  MEM i (fn_insts f) /\ i.inst_outputs = [v] /\ i.inst_opcode = PHI /\
  trial_class_var local f v ==>
  ?bl bb. lookup_block bl f.fn_blocks = SOME bb /\ MEM i bb.bb_instructions /\
    !l op. MEM (l,op) (sccp_phi_pairs i.inst_operands) /\ reachable f l /\
            fn_succ f l bl ==> sel_dep local f op
Proof
  simp[trial_class_var_def] >> strip_tac >>
  `!j. fn_def_of f v j ==> j = i` by (simp[fn_def_of_def] >> metis_tac[MEM]) >>
  FIRST [qpat_x_assum `sel_dep _ _ _` (mp_tac o ONCE_REWRITE_RULE [sel_dep_cases]),
         qpat_x_assum `cds_short _ _ _` (mp_tac o ONCE_REWRITE_RULE [cds_short_cases]),
         qpat_x_assum `cds_check _ _ _` (mp_tac o ONCE_REWRITE_RULE [cds_check_cases]),
         qpat_x_assum `cds_word _ _` (mp_tac o ONCE_REWRITE_RULE [cds_word_cases])] >>
  simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality scfg_djmp_class_update:
  trial_class_lattice local f lat /\
  (trial_class_var local f v ==> trial_const_unknown cv) ==>
  trial_class_lattice local f (lat with sl_vals := lat.sl_vals |+ (v, cv))
Proof
  rw[trial_class_lattice_def, const_lookup_def, FLOOKUP_UPDATE] >>
  IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Triviality sel_dep_is_var:
  sel_dep local f op ==> ?v. op = Var v
Proof
  simp[Once sel_dep_cases, PULL_EXISTS] >> metis_tac[]
QED

Triviality scfg_djmp_eval_phi_class:
  wf_function f /\ lookup_block dst f.fn_blocks = SOME bb /\ MEM i bb.bb_instructions /\
  i.inst_opcode = PHI /\ reachable f src /\ fn_succ f src dst /\
  trial_class_lattice local f src_lat /\
  sccp_eval_phi_for_edge src src_lat.sl_vals i = SOME (v,cv) /\ trial_class_var local f v ==>
  trial_const_unknown cv
Proof
  strip_tac >>
  `MEM i (fn_insts f)` by metis_tac[lookup_block_MEM, lookup_block_label, fn_insts_MEM] >>
  gvs[sccp_eval_phi_for_edge_def, AllCaseEqs()] >>
  rename1 `FIND _ _ = SOME (lbl, op)` >>
  `MEM (lbl,op) (sccp_phi_pairs i.inst_operands) /\ lbl = src` by
    (conj_tac >- metis_tac[venomInstTheory.FIND_MEM] >>
     drule venomInstTheory.FIND_P >> simp[]) >>
  drule_all class_phi_output >> strip_tac >>
  `bl = dst` by
    metis_tac[wf_function_instruction_block, lookup_block_MEM, lookup_block_label] >>
  `sel_dep local f op` by metis_tac[] >>
  drule sel_dep_is_var >> strip_tac >>
  fs[trial_class_lattice_def, trial_class_var_def, const_eval_operand_def]
QED

Triviality scfg_djmp_phi_fold_class:
  !insts lat.
    trial_class_lattice local f lat /\
    EVERY (\i. !v cv. i.inst_opcode = PHI /\ trial_class_var local f v /\
      sccp_eval_phi_for_edge src src_lat.sl_vals i = SOME (v,cv) ==>
      trial_const_unknown cv) insts ==>
    trial_class_lattice local f
      (sccp_eval_phis_for_edge src src_lat.sl_vals insts lat)
Proof
  Induct >> simp[sccp_eval_phis_for_edge_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (irule o REWRITE_RULE [sccp_eval_phis_for_edge_def]) >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `sccp_eval_phi_for_edge src src_lat.sl_vals h` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  irule scfg_djmp_class_update >> metis_tac[]
QED

Triviality scfg_djmp_class_edge:
  wf_function f /\ trial_class_state_reach local f st /\ fn_succ f src dst ==>
  trial_class_lattice local f
    (sccp_edge_transfer f src dst (df_boundary sccp_bottom st src))
Proof
  strip_tac >> Cases_on `reachable f src`
  >- (qabbrev_tac `lat = df_boundary sccp_bottom st src` >>
      `trial_class_lattice local f lat` by metis_tac[trial_class_state_reach_def] >>
      simp[sccp_edge_transfer_def] >> IF_CASES_TAC >> simp[] >>
      Cases_on `lookup_block dst f.fn_blocks` >>
      simp[]
      >- fs[sccp_eval_phis_for_edge_def, trial_class_lattice_def] >>
      irule scfg_djmp_phi_fold_class >>
      simp[trial_class_lattice_def, EVERY_MEM] >>
      rpt strip_tac
      >- (irule scfg_djmp_eval_phi_class >>
          qexistsl [`x`, `dst`, `f`, `i`, `local`, `src`, `lat`, `v`] >> simp[]) >>
      fs[trial_class_lattice_def] >> metis_tac[]) >>
  metis_tac[scfg_djmp_class_from_unreachable, scfg_djmp_class_bottom]
QED

Theorem scfg_djmp_class_joined_reach:
  !local f st lbl.
    wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\ reachable f lbl /\
    sccp_measure_inv f st /\ trial_class_state_reach local f st ==>
    trial_class_lattice local f (sccp_joined f st lbl)
Proof
  rpt strip_tac >>
  qabbrev_tac `edges = MAP (\nbr. sccp_edge_transfer f nbr lbl
    (df_boundary sccp_bottom st nbr)) (cfg_preds_of (cfg_analyze f) lbl)` >>
  `EVERY (trial_class_lattice local f) edges` by
    (simp[Abbr `edges`, EVERY_MAP, EVERY_MEM] >> rpt strip_tac >>
     irule scfg_djmp_class_edge >>
     metis_tac[fn_succ_cfg_analyze, cfg_edge_symmetry_uncond]) >>
  `trial_class_lattice local f (FOLDL sccp_join sccp_bottom edges)` by
    metis_tac[scfg_djmp_class_bottom, scfg_djmp_class_join_list] >>
  `trial_class_lattice local f (sccp_bottom with sl_executable := T)` by
    (simp[trial_class_lattice_def, sccp_bottom_def, const_lookup_def,
          trial_const_unknown_def]) >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[sccp_joined_def] >>
  Cases_on `edges` >> Cases_on `fn_entry_label f` >>
  gvs[] >> rpt IF_CASES_TAC >> simp[scfg_djmp_class_join]
QED

Triviality cds_operand_class:
  cds_operand local f i op ==> ?v. op = Var v /\ trial_class_var local f v
Proof
  rw[cds_operand_def] >>
  fs[cds_local_def, trial_class_var_def, Once cds_word_cases] >> metis_tac[]
QED

Triviality class_computation:
  MEM i (fn_insts f) /\ i.inst_outputs = [v] /\ trial_class_var local f v ==>
  i.inst_opcode = PHI \/ i.inst_opcode = CALLDATASIZE \/ i.inst_opcode = CALLDATALOAD \/
  ?u. MEM (Var u) i.inst_operands /\ trial_class_var local f u
Proof
  simp[trial_class_var_def] >> strip_tac >>
  `!j. fn_def_of f v j ==> j = i` by (simp[fn_def_of_def] >> metis_tac[MEM]) >>
  FIRST [qpat_x_assum `sel_dep _ _ _` (mp_tac o ONCE_REWRITE_RULE [sel_dep_cases]),
         qpat_x_assum `cds_short _ _ _` (mp_tac o ONCE_REWRITE_RULE [cds_short_cases]),
         qpat_x_assum `cds_check _ _ _` (mp_tac o ONCE_REWRITE_RULE [cds_check_cases]),
         qpat_x_assum `cds_word _ _` (mp_tac o ONCE_REWRITE_RULE [cds_word_cases])] >>
  simp[] >> rpt strip_tac >> gvs[] >>
  imp_res_tac cds_operand_class >> imp_res_tac sel_dep_is_var >>
  gvs[trial_class_var_def] >>
  metis_tac[cds_word_cases, cds_short_cases, cds_check_cases, MEM]
QED

Triviality sccp_bottom_updates_class:
  trial_class_lattice local f lat ==>
  trial_class_lattice local f
    (lat with sl_vals := FOLDL (\m v. m |+ (v, CL_Bottom)) lat.sl_vals outs)
Proof
  rw[trial_class_lattice_def, const_lookup_def] >>
  Cases_on `MEM v outs` >>
  fs[foldl_fupdate_bottom, trial_const_unknown_def] >>
  metis_tac[]
QED

Theorem scfg_djmp_class_transfer:
  MEM i (fn_insts f) /\ trial_class_lattice local f lat ==>
  trial_class_lattice local f (sccp_transfer_inst f i lat)
Proof
  strip_tac >> Cases_on `is_terminator i.inst_opcode`
  >- fs[trial_class_lattice_def, sccp_transfer_terminator_vals] >>
  Cases_on `~lat.sl_executable` >- simp[sccp_transfer_inst_def] >>
  Cases_on `i.inst_opcode = PHI` >>
  simp[sccp_transfer_inst_def, sccp_bottom_updates_class] >>
  Cases_on `i.inst_outputs` >> simp[] >>
  rename1 `i.inst_outputs = v::outs` >>
  Cases_on `outs`
  >- (Cases_on `i.inst_opcode = ASSIGN` >> simp[]
      >- (Cases_on `i.inst_operands` >> simp[]
          >- simp[SIMP_RULE list_ss [] (Q.INST [`outs` |-> `[v]`] sccp_bottom_updates_class)] >>
          rename1 `i.inst_operands = op::ops` >> Cases_on `ops` >> simp[]
          >- (irule scfg_djmp_class_update >> simp[] >> strip_tac >>
              drule_all class_computation >> simp[] >> strip_tac >> gvs[] >>
              fs[trial_class_lattice_def, const_eval_operand_def]) >>
          simp[SIMP_RULE list_ss [] (Q.INST [`outs` |-> `[v]`] sccp_bottom_updates_class)]) >>
      Cases_on `is_sccp_foldable i.inst_opcode` >> simp[] >>
      irule scfg_djmp_class_update >> simp[trial_const_unknown_def]
      >> disch_tac >> drule_all class_computation >> strip_tac >>
      gvs[is_sccp_foldable_def] >>
      irule (REWRITE_RULE [trial_const_unknown_def] scfg_djmp_class_fold) >>
      fs[trial_class_lattice_def, trial_const_unknown_def] >> metis_tac[]) >>
  rename1 `i.inst_outputs = v::other::rest` >>
  `trial_class_lattice local f
    (lat with sl_vals := FOLDL (\m w. m |+ (w, CL_Bottom)) lat.sl_vals
       (v::other::rest))` by metis_tac[sccp_bottom_updates_class] >>
  gvs[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `i.inst_operands` >> simp[] >>
  rename1 `i.inst_operands = op::ops` >> Cases_on `ops` >> simp[]
QED
