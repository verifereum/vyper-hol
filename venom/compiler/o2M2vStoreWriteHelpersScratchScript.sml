(* Write-member and AssignElimination facts shared by the two scratch trials. *)
Theory o2M2vStoreWriteHelpersScratch
Ancestors
  o2M2vStoreLineScratch assignElimDefs assignElimMap assignElimStructure
  assignElimPassProofs passSharedDefs o1ContractMakeSsaPtrOk
  makeSsaCurrentCfg venomWf venomWfProps venomInst venomFnInstsProofs
  finite_map list rich_list pred_set arithmetic
  sccpDefs sccpConvergence dfAnalyzeDefs dfAnalyzeProofs worklistDefs
  worklistWfProofs makeSsaCurrentProps venomExecProps cfgDefs
  sccpProofsBase o2ScfgDjumpSccp simplifyCfgLabelProps simplifyCfgDataflow
  venomInstructionPositionProps indexedLists venomExecProofs memLocDefs

Theorem m2v_ssa_one_def:
  ssa_form fn /\ MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) = 1
Proof
  strip_tac >>
  `MEM d (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
    (irule makeSsaCurrentCfgTheory.ssa_outputs_single_def >> fs[wf_ssa_def,ssa_form_def]) >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)` >> fs[] >> Cases_on `t` >> fs[]
QED

(* ===== Unique write-member producers (shared by SCCP and affine folding) ===== *)

Theorem m2v_unique_def_owner:
  LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn)) = 1 /\
  MEM i (fn_insts fn) /\ MEM j (fn_insts fn) /\
  MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> i = j
Proof
  simp[LENGTH_EQ_1] >> strip_tac >> rename1 `FILTER _ _ = [d]` >>
  `MEM i [d] /\ MEM j [d]` by
    (qpat_assum `FILTER _ _ = [d]` (pure_rewrite_tac o single o SYM) >> simp[MEM_FILTER]) >>
  fs[]
QED

Theorem m2v_write_member_source:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
  a.inst_outputs = [ao] /\ m2v_write_member k fn ao w /\
  MEM i (fn_insts fn) /\ MEM w i.inst_outputs ==>
  (i = a /\ w = ao) \/
  (?u. i.inst_outputs = [w] /\ m2v_write_member k fn ao u /\
       (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
        k <= 4 /\
        (i.inst_opcode = ADD /\
          (i.inst_operands = [Var u; Lit 0w] \/ i.inst_operands = [Lit 0w; Var u]) \/
         i.inst_opcode = SUB /\ i.inst_operands = [Var u; Lit 0w])))
Proof
  strip_tac >> qpat_x_assum `m2v_write_member _ _ _ _` mp_tac >>
  simp[Once m2v_write_member_cases] >> strip_tac >>
  metis_tac[m2v_unique_def_owner, MEM]
QED

Theorem m2v_write_member_defining_inst:
  ~(k <= 4) /\ MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
  a.inst_outputs = [ao] /\ m2v_write_member k fn ao w /\
  MEM i (fn_insts fn) /\ MEM w i.inst_outputs ==>
  i = a \/ (?u. i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\
                i.inst_outputs = [w] /\ m2v_write_member k fn ao u)
Proof
  strip_tac >> drule_all m2v_write_member_source >> simp[] >> metis_tac[]
QED

Theorem m2v_ae_copy_source:
  FLOOKUP (assign_elim_copy fn) v = SOME src ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\
      i.inst_outputs = [v] /\ i.inst_operands = [src] /\
      is_forwardable_assign (phi_used_vars fn) i
Proof
  strip_tac >> drule assign_elim_copy_lookup >> strip_tac >>
  metis_tac[MEM_fn_insts, assign_elim_forwardable_shape]
QED

Theorem m2v_ae_inst_mem:
  MEM j (fn_insts (assign_elim_function fn)) <=>
  ?i. MEM i (fn_insts fn) /\ ~is_forwardable_assign (phi_used_vars fn) i /\
    j = if i.inst_opcode = PHI then i
        else subst_operands_map (assign_elim_copies fn) i
Proof
  pure_once_rewrite_tac[mssa_mem_fn_insts] >>
  simp[pin_block_mem, pin_list_mem, PULL_EXISTS] >>
  metis_tac[mssa_mem_fn_insts]
QED

(* The substitution includes one lookup before calling the resolver. *)
Theorem m2v_ae_subst_resolve:
  subst_op_map (assign_elim_copies fn) (Var v) =
    assign_elim_resolve (assign_elim_copy fn) (SUC (LENGTH (fn_insts fn))) (Var v)
Proof
  simp[subst_op_map_def, assign_elim_copies_def, finite_mapTheory.FLOOKUP_o_f,
       assign_elim_resolve_def] >> Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[]
QED

Theorem m2v_ae_copy_owner[local]:
  LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn)) = 1 /\
  MEM i (fn_insts fn) /\ i.inst_outputs = [v] ==>
  FLOOKUP (assign_elim_copy fn) v =
    if is_forwardable_assign (phi_used_vars fn) i
    then SOME (HD i.inst_operands) else NONE
Proof
  strip_tac >> Cases_on `FLOOKUP (assign_elim_copy fn) v`
  >- (fs[finite_mapTheory.flookup_thm, assign_elim_copy_domain] >> metis_tac[]) >>
  drule m2v_ae_copy_source >> strip_tac >>
  `?src. i.inst_operands = [src] /\
         FLOOKUP (assign_elim_copy fn) v = SOME src /\
         is_forwardable_assign (phi_used_vars fn) i` by
    metis_tac[m2v_unique_def_owner, MEM] >> gvs[]
QED

Theorem m2v_ae_write_resolve[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
  !n v. m2v_write_member 7 fn ao v ==>
    ?w. assign_elim_resolve (assign_elim_copy fn) n (Var v) = Var w /\
        m2v_write_member 7 fn ao w
Proof
  strip_tac >> Induct >- simp[assign_elim_resolve_def] >>
  gen_tac >> strip_tac >> simp[assign_elim_resolve_def] >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
  drule m2v_ae_copy_source >> strip_tac >>
  `MEM v i.inst_outputs` by simp[] >>
  `i <> a` by (strip_tac >> gvs[]) >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`k` |-> `7`] m2v_write_member_defining_inst)) >>
  simp[] >> strip_tac >> gvs[]
QED

Theorem m2v_ae_resolve_stable[local]:
  !n op w. assign_elim_resolve m n op = Var w /\ FLOOKUP m w = NONE ==>
    assign_elim_resolve m (SUC n) op = Var w
Proof
  Induct >- simp[assign_elim_resolve_def] >>
  Cases >> simp[assign_elim_resolve_def] >>
  rename1 `FLOOKUP m v` >> Cases_on `FLOOKUP m v` >> simp[] >>
  rpt strip_tac >> first_x_assum drule_all >> simp[Once assign_elim_resolve_def]
QED

(* The available-copy bound applies at the old ASSIGN's own use of u.
   Once resolution reaches a variable outside the copy domain, taking one
   more step (the extra lookup built into the substitution map) is harmless. *)
Theorem m2v_ae_write_normalize[local]:
  wf_function fn /\ wf_ssa fn /\ MEM a (fn_insts fn) /\
  a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\
  m2v_write_member 7 fn ao u ==>
  assign_elim_resolve (assign_elim_copy fn) (LENGTH (fn_insts fn)) (Var u) =
  subst_op_map (assign_elim_copies fn) (Var u)
Proof
  strip_tac >> drule_all m2v_ae_write_resolve >>
  disch_then (qspec_then `LENGTH (fn_insts fn)` mp_tac) >>
  disch_then (qx_choose_then `w` strip_assume_tac) >>
  qpat_assum `MEM i (fn_insts fn)` (mp_tac o MATCH_MP fn_insts_mem_block) >>
  disch_then (qx_choose_then `bb` strip_assume_tac) >>
  `def_available_at fn bb (SOME i) u` by
    (fs[wf_ssa_def, def_dominates_uses_def] >> first_x_assum drule_all >> simp[]) >>
  `CARD (FDOM (assign_elim_copy fn) INTER
          {x | def_available_at fn bb (SOME i) x}) <= LENGTH (fn_insts fn)` by
    (irule arithmeticTheory.LESS_EQ_TRANS >> qexists `CARD (FDOM (assign_elim_copy fn))` >>
     simp[assign_elim_copy_domain_bound, pred_setTheory.CARD_SUBSET]) >>
  `ssa_form fn /\ fn_defs_reach_uses fn` by metis_tac[wf_ssa_def, venomWfPropsTheory.wf_ssa_defs_reach_uses] >>
  `w NOTIN FDOM (assign_elim_copy fn)` by
    (mp_tac (Q.SPECL [`LENGTH (fn_insts fn)`,`bb`,`SOME i`,`Var u`]
       (Q.GENL [`n`,`bb`,`point`,`op`] (SPEC_ALL assign_elim_resolve_available))) >> simp[]) >>
  `FLOOKUP (assign_elim_copy fn) w = NONE` by simp[finite_mapTheory.flookup_thm] >>
  simp[m2v_ae_subst_resolve] >> metis_tac[m2v_ae_resolve_stable]
QED

Theorem m2v_ae_write_forward:
  wf_function fn /\ wf_ssa fn /\ MEM a (fn_insts fn) /\
  a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
  !v. m2v_write_member 7 fn ao v ==>
      ?w. subst_op_map (assign_elim_copies fn) (Var v) = Var w /\
          m2v_write_member 8 (assign_elim_function fn) ao w
Proof
  strip_tac >>
  `ssa_form (assign_elim_function fn)` by metis_tac[wf_ssa_def, assign_elim_pin_preserves_ssa_form] >>
  ho_match_mp_tac m2v_write_member_strongind >> simp[] >> conj_tac
  >- (strip_tac >>
      `~is_forwardable_assign (phi_used_vars fn) a` by
        (strip_tac >> drule assign_elim_forwardable_shape >> simp[]) >>
      `FLOOKUP (assign_elim_copy fn) ao = NONE` by (drule_all m2v_ae_copy_owner >> simp[]) >>
      simp[m2v_ae_subst_resolve, assign_elim_resolve_def] >>
      irule (cj 1 m2v_write_member_rules) >> irule m2v_ssa_one_def >>
      simp[] >> qexists `subst_operands_map (assign_elim_copies fn) a` >>
      simp[subst_operands_map_def, m2v_ae_inst_mem] >> qexists `a` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  rename [`i.inst_outputs = [dst]`, `i.inst_operands = [Var src]`,
          `subst_op_map (assign_elim_copies fn) (Var src) = Var norm`] >>
  drule_all m2v_ae_copy_owner >> strip_tac >>
  Cases_on `is_forwardable_assign (phi_used_vars fn) i` >> fs[]
  >- (drule_all m2v_ae_write_normalize >> strip_tac >>
      qexists `norm` >> simp[SimpLHS, m2v_ae_subst_resolve, Once assign_elim_resolve_def]) >>
  qexists `dst` >> conj_tac
  >- simp[m2v_ae_subst_resolve, Once assign_elim_resolve_def] >>
  `MEM (subst_operands_map (assign_elim_copies fn) i) (fn_insts (assign_elim_function fn))` by
    (simp[m2v_ae_inst_mem] >> qexists `i` >> simp[]) >>
  irule (cj 2 m2v_write_member_rules) >> conj_tac
  >- (irule m2v_ssa_one_def >> simp[] >>
      qexists `subst_operands_map (assign_elim_copies fn) i` >> simp[subst_operands_map_def]) >>
  qexistsl [`subst_operands_map (assign_elim_copies fn) i`, `norm`] >>
  simp[subst_operands_map_def]
QED

Theorem m2v_sccp_fold_valid[local]:
  P sccp_bottom /\ P (sccp_bottom with sl_executable := T) /\
  (!a b. P a /\ P b ==> P (sccp_join a b)) /\
  (!src dst a. P a ==> P (sccp_edge_transfer fn src dst a)) /\
  (!i a. MEM i (fn_insts fn) /\ P a ==> P (sccp_transfer_inst fn i a)) /\
  df_values_valid P st ==>
  P (FST (df_fold_block Forward (sccp_transfer_inst fn) lbl
    (case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
    (sccp_joined fn st lbl))) /\
  (!k v. FLOOKUP (SND (df_fold_block Forward (sccp_transfer_inst fn) lbl
    (case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
    (sccp_joined fn st lbl))) k = SOME v ==> P v)
Proof
  strip_tac >>
  `P (sccp_joined fn st lbl)` by
    (simp[GSYM sccp_joined_eq] >> match_mp_tac df_joined_val_P >>
     Cases_on `fn_entry_label fn` >> fs[df_values_valid_def] >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `instrs = case lookup_block lbl fn.fn_blocks of
                           NONE => [] | SOME bb => bb.bb_instructions` >>
  `!i. MEM i instrs ==> MEM i (fn_insts fn)` by
    (Cases_on `lookup_block lbl fn.fn_blocks` >> fs[Abbr `instrs`] >>
     metis_tac[venomExecPropsTheory.lookup_block_MEM, MEM_fn_insts]) >>
  Cases_on `df_fold_block Forward (sccp_transfer_inst fn) lbl instrs (sccp_joined fn st lbl)` >>
  simp[] >> drule df_fold_block_forward_invariant >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem m2v_sccp_process_valid[local]:
  P sccp_bottom /\ P (sccp_bottom with sl_executable := T) /\
  (!a b. P a /\ P b ==> P (sccp_join a b)) /\
  (!src dst a. P a ==> P (sccp_edge_transfer fn src dst a)) /\
  (!i a. MEM i (fn_insts fn) /\ P a ==> P (sccp_transfer_inst fn i a)) /\
  df_values_valid P st ==>
  df_values_valid P (df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
    sccp_edge_transfer fn (OPTION_MAP (\l. (l, sccp_bottom with sl_executable := T))
      (fn_entry_label fn)) (cfg_analyze fn) fn.fn_blocks lbl st)
Proof
  strip_tac >>
  `P (FST (df_fold_block Forward (sccp_transfer_inst fn) lbl
    (case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
    (sccp_joined fn st lbl)))` by metis_tac[m2v_sccp_fold_valid] >>
  `P (df_boundary sccp_bottom st lbl)` by
    (fs[df_boundary_def, df_values_valid_def] >>
     Cases_on `FLOOKUP st.ds_boundary lbl` >> simp[] >> metis_tac[]) >>
  simp_tac std_ss [sccp_process_eq, pairTheory.ELIM_UNCURRY, LET_THM] >>
  IF_CASES_TAC >> simp[df_values_valid_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  fs[df_values_valid_def] >> rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem m2v_sccp_worklist_valid:
  wf_function fn /\ P sccp_bottom /\ P (sccp_bottom with sl_executable := T) /\
  (!a b. P a /\ P b ==> P (sccp_join a b)) /\
  (!src dst a. P a ==> P (sccp_edge_transfer fn src dst a)) /\
  (!i a. MEM i (fn_insts fn) /\ P a ==> P (sccp_transfer_inst fn i a)) ==>
  df_values_valid P (SND (While$WHILE (\p. FST p <> []) (sccp_worklist_step fn)
    ((case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]),
     init_df_state sccp_bottom (fn_labels fn))))
Proof
  strip_tac >>
  qabbrev_tac `queue = case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]` >>
  qabbrev_tac `initial = init_df_state sccp_bottom (fn_labels fn)` >>
  qabbrev_tac `process = df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
    sccp_edge_transfer fn (OPTION_MAP (\l. (l, sccp_bottom with sl_executable := T))
      (fn_entry_label fn)) (cfg_analyze fn) fn.fn_blocks` >>
  qabbrev_tac `changed = \l old new. df_boundary sccp_bottom new l <> df_boundary sccp_bottom old l` >>
  qabbrev_tac `deps = cfg_succs_of (cfg_analyze fn)` >>
  qabbrev_tac `result = wl_iterate changed process deps queue initial` >>
  `(?n. FST (FUNPOW (wl_step changed process deps) n (queue,initial)) = []) /\
   While$WHILE (\p. FST p <> []) (sccp_worklist_step fn) (queue,initial) = result` by
    (qspecl_then [`fn`,`process`,`queue`,`initial`,`result`] mp_tac sccp_worklist_converges >>
     simp[Abbr `result`, Abbr `process`, Abbr `queue`, Abbr `initial`, Abbr `deps`, Abbr `changed`] >>
     strip_tac >> simp[]) >>
  `df_values_valid P initial` by
    (simp[Abbr `initial`, init_df_state_def, df_values_valid_def] >>
     metis_tac[foldl_fempty_val]) >>
  `!lbl st. df_values_valid P st ==> df_values_valid P (process lbl st)` by
    (simp[Abbr `process`] >> rpt strip_tac >> irule m2v_sccp_process_valid >> simp[]) >>
  `!p. df_values_valid P (SND p) /\ FST p <> [] ==>
       df_values_valid P (SND (wl_step changed process deps p))` by
    (Cases >> rename1 `FST (todo,st) <> []` >> Cases_on `todo` >>
     simp[wl_step_def] >> IF_CASES_TAC >> simp[]) >>
  qspecl_then [`changed`, `process`, `deps`, `queue`, `initial`, `\p. df_values_valid P (SND p)`]
    mp_tac wl_iterate_exit_invariant >> simp[] >>
  fs[Abbr `result`] >> metis_tac[]
QED

Theorem m2v_sccp_populate_valid:
  P sccp_bottom /\ P (sccp_bottom with sl_executable := T) /\
  (!a b. P a /\ P b ==> P (sccp_join a b)) /\
  (!src dst a. P a ==> P (sccp_edge_transfer fn src dst a)) /\
  (!i a. MEM i (fn_insts fn) /\ P a ==> P (sccp_transfer_inst fn i a)) /\
  df_values_valid P st ==>
  !k v. FLOOKUP (df_populate_inst Forward sccp_bottom sccp_join sccp_transfer_inst
    sccp_edge_transfer fn (OPTION_MAP (\l. (l, sccp_bottom with sl_executable := T))
      (fn_entry_label fn)) (cfg_analyze fn) fn.fn_blocks lbls st).ds_inst k = SOME v ==> P v
Proof
  strip_tac >> simp[populate_inst_ds_inst, sccp_joined_eq, pairTheory.ELIM_UNCURRY] >>
  qho_match_abbrev_tac `!k v. FLOOKUP (FOLDL (\acc l. FUNION (m l) acc) st.ds_inst lbls)
                                k = SOME v ==> P v` >>
  `!l k v. FLOOKUP (m l) k = SOME v ==> P v` by
    (simp[Abbr `m`] >> qx_gen_tac `lbl` >>
     mp_tac (Q.INST [`lbl` |-> `lbl`] m2v_sccp_fold_valid) >>
     (impl_tac >- asm_rewrite_tac[]) >> strip_tac >> first_assum ACCEPT_TAC) >>
  qspecl_then [`lbls`, `\acc l. FUNION (m l) acc`, `st.ds_inst`,
               `\fm. !k v. FLOOKUP fm k = SOME v ==> P v`]
    mp_tac makeSsaCurrentPropsTheory.FOLDL_preserves >>
  (impl_tac >-
    (simp_tac std_ss [] >> conj_tac
     >- (rpt strip_tac >> fs[df_flookup_funion, AllCaseEqs()] >> metis_tac[])
     >> fs[df_values_valid_def])) >> simp[]
QED


Theorem m2v_sccp_transfer_write_vars[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  MEM i (fn_insts fn) /\
  (!w c. m2v_write_member 5 fn ao w ==> const_lookup lat.sl_vals w <> CL_Const c) ==>
  !w c. m2v_write_member 5 fn ao w ==>
        const_lookup (sccp_transfer_inst fn i lat).sl_vals w <> CL_Const c
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM w i.inst_outputs`
  >- (`i = a \/ (?u. i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\
                      i.inst_outputs = [w] /\ m2v_write_member 5 fn ao u)` by
        (irule m2v_write_member_defining_inst >> simp[] >> metis_tac[]) >>
      pop_assum strip_assume_tac >>
      fs[sccp_transfer_inst_def, is_terminator_def, is_sccp_foldable_def,
         const_eval_operand_def] >>
      IF_CASES_TAC >> gvs[const_lookup_def, finite_mapTheory.FLOOKUP_UPDATE] >>
      metis_tac[]) >>
  `FLOOKUP (sccp_transfer_inst fn i lat).sl_vals w = FLOOKUP lat.sl_vals w` by
    simp[sccp_transfer_non_output_flookup] >>
  fs[const_lookup_def]
QED

Theorem m2v_sccp_edge_write_vars[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  (!w c. m2v_write_member 5 fn ao w ==> const_lookup lat.sl_vals w <> CL_Const c) ==>
  !w c. m2v_write_member 5 fn ao w ==>
        const_lookup (sccp_edge_transfer fn src dst lat).sl_vals w <> CL_Const c
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  simp[sccp_edge_transfer_def] >> IF_CASES_TAC
  >- simp[sccp_bottom_def, const_lookup_def] >>
  `!i. MEM i (case lookup_block dst fn.fn_blocks of
                NONE => [] | SOME bb => bb.bb_instructions) /\
       i.inst_opcode = PHI ==> ~MEM w i.inst_outputs` by
    (Cases_on `lookup_block dst fn.fn_blocks` >> simp[] >> rpt strip_tac >>
     `MEM i (fn_insts fn)` by metis_tac[venomExecPropsTheory.lookup_block_MEM, MEM_fn_insts] >>
     mp_tac (Q.INST [`k` |-> `5`] m2v_write_member_defining_inst) >>
     simp[] >> strip_tac >> gvs[]) >>
  `const_lookup lat.sl_vals w <> CL_Const c` by metis_tac[] >>
  drule sccp_eval_phis_preserves_non_phi >>
  disch_then (qspecl_then [`src`, `lat.sl_vals`, `lat with sl_targets := FEMPTY`] mp_tac) >>
  fs[const_lookup_def]
QED

Theorem m2v_sccp_join_not_const[local]:
  (!c. const_lookup a.sl_vals w <> CL_Const c) /\
  (!c. const_lookup b.sl_vals w <> CL_Const c) ==>
  !c. const_lookup (sccp_join a b).sl_vals w <> CL_Const c
Proof
  simp[const_lookup_sccp_join] >>
  Cases_on `const_lookup a.sl_vals w` >>
  Cases_on `const_lookup b.sl_vals w` >> simp[const_meet_def] >>
  IF_CASES_TAC >> simp[]
QED

Theorem m2v_sccp_write_vars_not_const:
  wf_function fn /\ MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  m2v_write_member 5 fn ao w ==>
  const_lookup (df_at sccp_bottom (sccp_df_analyze fn) lbl j).sl_vals w <> CL_Const c
Proof
  strip_tac >>
  qabbrev_tac `P = \lat. !w c. m2v_write_member 5 fn ao w ==>
                               const_lookup lat.sl_vals w <> CL_Const c` >>
  `P sccp_bottom /\ P (sccp_bottom with sl_executable := T)` by
    simp[Abbr `P`, sccp_bottom_def, const_lookup_def] >>
  `!a b. P a /\ P b ==> P (sccp_join a b)` by
    (simp[Abbr `P`] >> metis_tac[m2v_sccp_join_not_const]) >>
  `!i lat. MEM i (fn_insts fn) /\ P lat ==> P (sccp_transfer_inst fn i lat)` by
    (simp[Abbr `P`] >> metis_tac[m2v_sccp_transfer_write_vars]) >>
  `!src dst lat. P lat ==> P (sccp_edge_transfer fn src dst lat)` by
    (simp[Abbr `P`] >> metis_tac[m2v_sccp_edge_write_vars]) >>
  `!k v. FLOOKUP (sccp_df_analyze fn).ds_inst k = SOME v ==> P v` by
    (rewrite_tac[sccp_analysis_worklist] >> match_mp_tac m2v_sccp_populate_valid >>
     simp[] >> irule m2v_sccp_worklist_valid >> simp[]) >>
  `P (df_at sccp_bottom (sccp_df_analyze fn) lbl j)` by
    (simp[df_at_def] >> Cases_on `FLOOKUP (sccp_df_analyze fn).ds_inst (lbl,j)` >>
     simp[] >> metis_tac[]) >>
  fs[Abbr `P`] >> metis_tac[]
QED

Theorem m2v_sccp_site_transport:
  wf_function f /\ fn_inst_wf f /\ sccp_function f = SOME g ==>
  g.fn_blocks = MAP (sccp_transform_block f) f.fn_blocks /\
  fn_entry_label g = fn_entry_label f /\
  (!path. is_fn_path g path ==> is_fn_path f path) /\
  (!path j k n i. fn_path_inst_before g path j (k,n) i <=>
     k < LENGTH path /\ (k = LENGTH path - 1 ==> n < j) /\
     ?bb. MEM bb f.fn_blocks /\ bb.bb_label = EL k path /\
          n < LENGTH bb.bb_instructions /\
          EL n (sccp_transform_block f bb).bb_instructions = i)
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  simp[scfg_sccp_entry, fn_path_inst_before_def, MEM_MAP, PULL_EXISTS,
       scfg_sccp_block_image] >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g)` by
    metis_tac[wf_function_def, scfg_sccp_labels] >>
  `!a b. fn_cfg_edge g a b ==> fn_cfg_edge f a b` by
    (simp[simplifyCfgLabelPropsTheory.fn_cfg_edge_iff_fn_succ] >>
     metis_tac[scfg_sccp_succ_subset]) >>
  metis_tac[simplifyCfgDataflowTheory.is_fn_path_edge_mono]
QED

Theorem m2v_sccp_mem_sites[local]:
  sccp_function f = SOME g ==>
  !i. MEM i (fn_insts g) <=>
     ?bb n. MEM bb f.fn_blocks /\ n < LENGTH bb.bb_instructions /\
            i = EL n (sccp_transform_block f bb).bb_instructions
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  gen_tac >> pure_once_rewrite_tac[mssa_mem_fn_insts] >>
  simp[MEM_MAP, PULL_EXISTS] >>
  simp_tac std_ss [MEM_EL, scfg_sccp_block_image, indexedListsTheory.LENGTH_MAPi, PULL_EXISTS] >>
  metis_tac[]
QED

Theorem m2v_sccp_inst_form:
  fn_inst_wf f /\ MEM bb f.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  i = EL n bb.bb_instructions /\ ni = EL n (sccp_transform_block f bb).bb_instructions /\
  vals = (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals ==>
  ni.inst_outputs = i.inst_outputs /\
  (ni = i \/ ni = i with inst_operands := MAP (const_subst_op vals) i.inst_operands \/
   (i.inst_opcode = JNZ /\ ni.inst_opcode = JMP) \/
   ((i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE) /\ ni = mk_nop_inst i))
Proof
  strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, MEM_EL] >>
  qpat_x_assum `ni = EL _ _` mp_tac >>
  simp[scfg_sccp_block_image] >> strip_tac >>
  mp_tac (Q.INST [`b` |-> `bb.bb_label`] scfg_sccp_inst_form) >>
  simp[] >> strip_tac >> gvs[]
QED

Theorem m2v_sccp_inst_origin[local]:
  fn_inst_wf f /\ MEM bb f.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  i = EL n bb.bb_instructions /\ ni = EL n (sccp_transform_block f bb).bb_instructions /\
  ni.inst_opcode <> JMP /\ ni.inst_opcode <> NOP ==>
  ni.inst_opcode = i.inst_opcode /\ ni.inst_outputs = i.inst_outputs /\
  (ni.inst_opcode = ALLOCA ==> ni = i) /\
  (!v. MEM (Var v) ni.inst_operands ==> MEM (Var v) i.inst_operands) /\
  (!v rest. ni.inst_operands = Var v :: rest ==>
    ?tail. i.inst_operands = Var v :: tail /\ LENGTH tail = LENGTH rest)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, MEM_EL] >>
  mp_tac (Q.INST [`vals` |-> `(df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals`]
    m2v_sccp_inst_form) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  qpat_x_assum `ni = EL _ _` kall_tac >> qpat_x_assum `i = EL _ _` kall_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac STRIP_ASSUME_TAC)
  >- fs[]
  >- (qpat_x_assum `ni = i with inst_operands := _` SUBST_ALL_TAC >>
      `!vals op v. const_subst_op vals op = Var v <=>
        op = Var v /\ !w. const_lookup vals v <> CL_Const w` by
        (rpt gen_tac >> Cases_on `op` >> simp[const_subst_op_def] >>
         rename1 `const_lookup vals u` >>
         Cases_on `u = v` >> gvs[] >> CASE_TAC >> simp[]) >>
      simp[] >> rpt conj_tac
      >- (strip_tac >> gvs[inst_wf_def, const_subst_op_def, instruction_component_equality])
      >- (simp[MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
      simp[MAP_EQ_CONS, PULL_EXISTS, EQ_SYM_EQ] >> metis_tac[])
  >> fs[passSharedDefsTheory.mk_nop_inst_def]
QED

Theorem m2v_sccp_data_origin[local]:
  fn_inst_wf f /\ sccp_function f = SOME g /\ MEM ni (fn_insts g) /\
  ni.inst_opcode <> JMP /\ ni.inst_opcode <> NOP ==>
  ?i. MEM i (fn_insts f) /\
      ni.inst_opcode = i.inst_opcode /\ ni.inst_outputs = i.inst_outputs /\
      (ni.inst_opcode = ALLOCA ==> ni = i) /\
      (!v. MEM (Var v) ni.inst_operands ==> MEM (Var v) i.inst_operands) /\
      (!v rest. ni.inst_operands = Var v :: rest ==>
        ?tail. i.inst_operands = Var v :: tail /\ LENGTH tail = LENGTH rest)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule m2v_sccp_mem_sites >> disch_then (qspec_then `ni` mp_tac) >> simp[] >>
  strip_tac >> qexists `EL n bb.bb_instructions` >>
  conj_tac >- metis_tac[MEM_fn_insts, MEM_EL] >>
  irule m2v_sccp_inst_origin >> simp[] >> qexistsl [`bb`, `f`, `n`] >> simp[]
QED

Theorem m2v_sccp_addr_back:
  fn_inst_wf f /\ sccp_function f = SOME g ==>
  !ao v. m2v_addr_member 6 g ao v ==> m2v_addr_member 5 f ao v
Proof
  strip_tac >> gen_tac >>
  ho_match_mp_tac m2v_addr_member_ind >> simp[cj 1 m2v_addr_member_rules] >>
  conj_tac
  >- (rpt strip_tac >>
      rename1 `MEM ni (fn_insts g)` >> mp_tac m2v_sccp_data_origin >>
      simp[] >> strip_tac >>
      irule (cj 2 m2v_addr_member_rules) >> metis_tac[LENGTH_NIL, LENGTH]) >>
  rpt strip_tac >>
  rename1 `MEM ni (fn_insts g)` >> mp_tac m2v_sccp_data_origin >>
  simp[] >> strip_tac >>
  irule (cj 3 m2v_addr_member_rules) >> metis_tac[]
QED

Theorem m2v_sccp_output_count[local]:
  fn_inst_wf f /\ sccp_function f = SOME g ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) =
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))
Proof
  strip_tac >>
  `MAP (\i. i.inst_outputs) (fn_insts g) = MAP (\i. i.inst_outputs) (fn_insts f)` by
    (drule scfg_sccp_blocks >> strip_tac >>
     simp[fn_insts_def, fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
     AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
     simp[Once LIST_EQ_REWRITE, scfg_sccp_block_image] >> rpt strip_tac >>
     rename1 `n < LENGTH bb.bb_instructions` >>
     mp_tac (Q.INST [`i` |-> `EL n bb.bb_instructions`,
                      `ni` |-> `EL n (sccp_transform_block f bb).bb_instructions`,
                      `vals` |-> `(df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals`]
       m2v_sccp_inst_form) >> simp[EL_MAP, scfg_sccp_block_image]) >>
  pop_assum (mp_tac o Q.AP_TERM `\l. LENGTH (FILTER (MEM v) l)`) >>
  simp[FILTER_MAP, combinTheory.o_DEF]
QED

Theorem m2v_sccp_assign_site[local]:
  n < LENGTH bb.bb_instructions /\ i = EL n bb.bb_instructions /\
  i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\
  (!c. const_lookup (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals u <>
       CL_Const c) ==>
  EL n (sccp_transform_block f bb).bb_instructions = i
Proof
  strip_tac >> simp[scfg_sccp_block_image] >>
  qpat_x_assum `i = EL _ _` (SUBST_ALL_TAC o SYM) >>
  IF_CASES_TAC >>
  Cases_on `const_lookup (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals u` >>
  gvs[sccp_inst_def, const_subst_op_def, instruction_component_equality]
QED

Theorem m2v_sccp_write_forward:
  fn_inst_wf f /\ sccp_function f = SOME g /\
  (!bb n u c. m2v_write_member 5 f ao u ==>
    const_lookup (df_at sccp_bottom (sccp_df_analyze f) bb n).sl_vals u <> CL_Const c) ==>
  !w. m2v_write_member 5 f ao w ==> m2v_write_member 6 g ao w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_sccp_output_count >> strip_tac >>
  drule m2v_sccp_mem_sites >> strip_tac >>
  ho_match_mp_tac m2v_write_member_strongind >> simp[cj 1 m2v_write_member_rules] >>
  rpt strip_tac >> rename1 `i.inst_operands = [Var u]` >>
  `?bb n. MEM bb f.fn_blocks /\ n < LENGTH bb.bb_instructions /\ i = EL n bb.bb_instructions`
    by metis_tac[mssa_mem_fn_insts, MEM_EL] >>
  `EL n (sccp_transform_block f bb).bb_instructions = i` by
    (irule m2v_sccp_assign_site >> simp[] >> qexists_tac `u` >> simp[]) >>
  `MEM i (fn_insts g)` by metis_tac[] >>
  irule (cj 2 m2v_write_member_rules) >> simp[] >> metis_tac[]
QED

Theorem m2v_sccp_writer_site[local]:
  fn_inst_wf f /\ MEM bb f.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  i = EL n bb.bb_instructions /\ ni = EL n (sccp_transform_block f bb).bb_instructions /\
  mem_write_ops i = SOME ops /\ ops.iao_ofst = Var w /\
  (!c. const_lookup (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals w <>
       CL_Const c) ==>
  ?nops. mem_write_ops ni = SOME nops /\ nops.iao_ofst = Var w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`vals` |-> `(df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals`]
    m2v_sccp_inst_form) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  qpat_x_assum `ni = EL _ _` kall_tac >> qpat_x_assum `i = EL _ _` kall_tac >>
  disch_then (CONJUNCTS_THEN2 kall_tac STRIP_ASSUME_TAC)
  >- fs[]
  >- (qabbrev_tac `subst = const_subst_op (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals` >>
      `subst (Var w) = Var w` by
        (simp[Abbr `subst`, const_subst_op_def] >> CASE_TAC >> gvs[]) >>
      `OPTREL (\a b. a.iao_ofst = subst b.iao_ofst /\ MEM b.iao_ofst i.inst_operands)
          (mem_write_ops ni) (mem_write_ops i)` by
        (irule mssa_write_offset_map >> fs[]) >>
      qpat_x_assum `ni = i with inst_operands := _` kall_tac >>
      Cases_on `mem_write_ops ni` >> fs[optionTheory.OPTREL_def] >> metis_tac[optionTheory.SOME_11])
  >> fs[memLocDefsTheory.mem_write_ops_def]
QED

Theorem m2v_sccp_guard_back:
  fn_inst_wf f /\ sccp_function f = SOME g /\
  MEM a (fn_insts g) /\ a.inst_opcode = ALLOCA /\
  (?st v x. MEM st (fn_insts g) /\ st.inst_opcode = MSTORE /\
            st.inst_operands = [Var v; x] /\ m2v_addr_member 6 g ao v) ==>
  MEM a (fn_insts f) /\
  (?st v x. MEM st (fn_insts f) /\ st.inst_opcode = MSTORE /\
            st.inst_operands = [Var v; x] /\ m2v_addr_member 5 f ao v)
Proof
  strip_tac >> conj_tac
  >- (mp_tac (Q.INST [`ni` |-> `a`] m2v_sccp_data_origin) >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`ni` |-> `st`] m2v_sccp_data_origin) >> simp[] >> strip_tac >>
  gvs[LENGTH_EQ_NUM_compute] >>
  metis_tac[m2v_sccp_addr_back]
QED

Theorem m2v_sccp_read_site:
  fn_inst_wf f /\ sccp_function f = SOME g /\ MEM nb g.fn_blocks /\
  j < LENGTH nb.bb_instructions /\
  (ni.inst_opcode = MLOAD \/ ni.inst_opcode = RETURN) /\
  ni = EL j nb.bb_instructions /\ ni.inst_operands = Var v :: rest ==>
  ?bb tail. MEM bb f.fn_blocks /\ bb.bb_label = nb.bb_label /\
    j < LENGTH bb.bb_instructions /\
    (EL j bb.bb_instructions).inst_opcode = ni.inst_opcode /\
    (EL j bb.bb_instructions).inst_operands = Var v :: tail
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> drule scfg_sccp_blocks >>
  strip_tac >> qpat_x_assum `MEM nb g.fn_blocks` mp_tac >> simp[MEM_MAP] >>
  disch_then (qx_choose_then `bb` (map_every assume_tac o CONJUNCTS)) >>
  `j < LENGTH bb.bb_instructions` by fs[scfg_sccp_block_image] >>
  mp_tac (Q.INST [`i` |-> `EL j bb.bb_instructions`, `n` |-> `j`] m2v_sccp_inst_origin) >>
  (impl_tac >- fs[]) >> strip_tac >> qexists_tac `bb` >>
  simp[cj 1 scfg_sccp_block_image] >> metis_tac[]
QED

Theorem m2v_sccp_alloca_before:
  wf_function f /\ fn_inst_wf f /\ sccp_function f = SOME g /\
  fn_path_inst_before g path j q a /\ a.inst_opcode = ALLOCA ==>
  fn_path_inst_before f path j q a
Proof
  Cases_on `q` >> rename1 `fn_path_inst_before g path j (k,n) a` >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_sccp_site_transport >> strip_tac >>
  qpat_x_assum `fn_path_inst_before g path j (k,n) a` mp_tac >> simp[] >>
  strip_tac >> simp[fn_path_inst_before_def] >> qexists_tac `bb` >> simp[] >>
  mp_tac (Q.INST [`i` |-> `EL n bb.bb_instructions`, `ni` |-> `a`] m2v_sccp_inst_origin) >>
  simp[]
QED

Theorem m2v_sccp_writer_before:
  wf_function f /\ fn_inst_wf f /\ sccp_function f = SOME g /\
  fn_path_inst_before f path j q i /\ mem_write_ops i = SOME ops /\
  ops.iao_ofst = Var w /\
  (!bb n c. const_lookup (df_at sccp_bottom (sccp_df_analyze f) bb n).sl_vals w <>
            CL_Const c) ==>
  ?ni nops. fn_path_inst_before g path j q ni /\ mem_write_ops ni = SOME nops /\
            nops.iao_ofst = Var w
Proof
  Cases_on `q` >> rename1 `fn_path_inst_before f path j (k,n) i` >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_sccp_site_transport >> strip_tac >>
  qpat_x_assum `fn_path_inst_before f path j (k,n) i` mp_tac >>
  simp[fn_path_inst_before_def] >> strip_tac >>
  mp_tac (Q.INST [`ni` |-> `EL n (sccp_transform_block f bb).bb_instructions`]
    m2v_sccp_writer_site) >> simp[] >>
  disch_then (qx_choose_then `nops` strip_assume_tac) >>
  qexistsl [`EL n (sccp_transform_block f bb).bb_instructions`, `nops`] >>
  simp[] >> qexists_tac `bb` >> simp[]
QED
