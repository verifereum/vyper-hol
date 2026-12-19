Theory o2ScfgDjumpSccpLiteral
Ancestors
  o2ScfgDjumpInvariantDefs sccpDefs sccpConvergence sccpProofsBase
  dfAnalyzeDefs dfAnalyzeProofs worklistDefs worklistWfProofs cfgDefs
  venomInst venomWf venomState venomFnInstsProofs venomExecProps
  finite_map list pair

Overload sccp_seed[local] = ``\f.
  OPTION_MAP (\l. (l,sccp_bottom with sl_executable := T)) (fn_entry_label f)``

Overload sccp_boundary_property[local] = ``\P st.
  !l v. FLOOKUP st.ds_boundary l = SOME v ==> P v``

Triviality sccp_fold_property:
  P sccp_bottom /\ P (sccp_bottom with sl_executable := T) /\
  (!a b. P a /\ P b ==> P (sccp_join a b)) /\
  (!a x y. P a ==> P (sccp_edge_transfer f x y a)) /\
  (!i a. MEM i (fn_insts f) /\ P a ==> P (sccp_transfer_inst f i a)) /\
  sccp_boundary_property P st /\
  df_fold_block Forward (sccp_transfer_inst f) l
    (case lookup_block l f.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
    (sccp_joined f st l) = (fv,im) ==>
  P fv /\ !k v. FLOOKUP im k = SOME v ==> P v
Proof
  strip_tac >> drule df_fold_block_forward_invariant >>
  disch_then (qspec_then `P` mp_tac) >>
  simp[] >>
  impl_tac
  >- (conj_tac
      >- (simp[GSYM sccp_joined_eq] >> irule df_joined_val_P >>
          Cases_on `fn_entry_label f` >> simp[] >> metis_tac[]) >>
      Cases_on `lookup_block l f.fn_blocks` >> simp[] >>
      metis_tac[lookup_block_MEM, MEM_fn_insts]) >>
  simp[]
QED

Triviality sccp_process_property:
  P sccp_bottom /\ P (sccp_bottom with sl_executable := T) /\
  (!a b. P a /\ P b ==> P (sccp_join a b)) /\
  (!a x y. P a ==> P (sccp_edge_transfer f x y a)) /\
  (!i a. MEM i (fn_insts f) /\ P a ==> P (sccp_transfer_inst f i a)) /\
  sccp_boundary_property P st ==>
  sccp_boundary_property P
    (df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
      sccp_edge_transfer f (sccp_seed f) (cfg_analyze f) f.fn_blocks l st)
Proof
  strip_tac >> simp[sccp_process_eq, LET_THM] >> pairarg_tac >> simp[] >>
  rename1 `df_fold_block _ _ l _ _ = (fv,im)` >>
  `P fv` by
    (mp_tac (Q.INST [`im` |-> `im`] sccp_fold_property) >>
     asm_rewrite_tac[] >> simp[]) >>
  `P (df_boundary sccp_bottom st l)` by
    (simp[df_boundary_def] >> CASE_TAC >> simp[] >> metis_tac[]) >>
  IF_CASES_TAC >> asm_rewrite_tac[] >>
  simp[FLOOKUP_UPDATE] >> rpt strip_tac >>
  Cases_on `l = l'` >> gvs[] >> metis_tac[]
QED

Triviality sccp_funion_property:
  !(ls:string list) (acc:(string # num) |-> sccp_lattice). (!k v. FLOOKUP acc k = SOME v ==> P v) /\
  (!l k v. MEM l ls /\ FLOOKUP (m l) k = SOME v ==> P v) ==>
  !k v. FLOOKUP (FOLDL (\a l. FUNION (m l) a) acc ls) k = SOME v ==> P v
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum (qspec_then `FUNION (m h) acc` mp_tac) >>
  simp[df_flookup_funion] >> impl_tac
  >- (rpt strip_tac >> Cases_on `FLOOKUP (m h) k'` >> gvs[] >> metis_tac[]) >>
  metis_tac[]
QED

Overload sccp_process[local] = ``\f.
  df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
    sccp_edge_transfer f (sccp_seed f) (cfg_analyze f) f.fn_blocks``

Overload sccp_queue[local] = ``\f.
  case fn_entry_label f of NONE => [] | SOME e => [e]``

Overload sccp_changed[local] = ``\(lbl:string) old new.
  df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl``

Overload sccp_initial[local] = ``\f. init_df_state sccp_bottom (fn_labels f)``

Theorem sccp_analysis_property:
  wf_function f /\
  P sccp_bottom /\ P (sccp_bottom with sl_executable := T) /\
  (!a b. P a /\ P b ==> P (sccp_join a b)) /\
  (!a x y. P a ==> P (sccp_edge_transfer f x y a)) /\
  (!i a. MEM i (fn_insts f) /\ P a ==> P (sccp_transfer_inst f i a)) ==>
  !l n. P (df_at sccp_bottom (sccp_df_analyze f) l n)
Proof
  strip_tac >>
  qabbrev_tac `result = wl_iterate sccp_changed (sccp_process f)
    (cfg_succs_of (cfg_analyze f)) (sccp_queue f) (sccp_initial f)` >>
  mp_tac (Q.SPECL [`f`, `sccp_process f`, `sccp_queue f`, `sccp_initial f`, `result`]
                  sccp_worklist_converges) >>
  impl_tac >- simp[Abbr `result`] >> strip_tac >>
  `sccp_boundary_property P (SND result)` by
    (mp_tac (Q.ISPECL [`sccp_changed`, `sccp_process f`, `cfg_succs_of (cfg_analyze f)`,
          `sccp_queue f`, `sccp_initial f`,
          `\p:(string list # sccp_lattice df_state). sccp_boundary_property P (SND p)`]
          wl_iterate_exit_invariant) >>
     impl_tac
     >- (rpt conj_tac
         >- metis_tac[]
         >- (simp[init_df_state_def] >> metis_tac[foldl_fempty_val])
         >> qx_gen_tac `work` >> PairCases_on `work` >>
            Cases_on `work0` >> simp[wl_step_def] >>
            IF_CASES_TAC >> simp[] >>
            mp_tac (Q.INST [`l` |-> `h`, `st` |-> `work1`] sccp_process_property) >>
            simp[] >> metis_tac[]) >>
     simp[Abbr `result`] >> metis_tac[]) >>
  simp[sccp_analysis_worklist, df_at_def, populate_inst_ds_inst, sccp_joined_eq] >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >>
  rpt gen_tac >>
  qabbrev_tac `m = \a. SND (df_fold_block Forward (sccp_transfer_inst f) a
    (case lookup_block a f.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
    (sccp_joined f (SND result) a))` >>
  CASE_TAC >> simp[] >>
  mp_tac (Q.SPECL [`fn_labels f`, `FEMPTY:(string # num) |-> sccp_lattice`]
                (Q.INST [`m` |-> `m`] sccp_funion_property)) >>
  impl_tac
  >- (simp[Abbr `m`] >> rpt strip_tac >>
      rename1 `FLOOKUP (SND (df_fold_block Forward _ a _ _)) k = SOME v` >>
      Cases_on `df_fold_block Forward (sccp_transfer_inst f) a
        (case lookup_block a f.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
        (sccp_joined f (SND result) a)` >>
      fs[] >> rename1 `df_fold_block _ _ a _ _ = (fv,im)` >>
      mp_tac (Q.INST [`st` |-> `SND (result:string list # sccp_lattice df_state)`, `fv` |-> `fv`, `im` |-> `im`,
        `l` |-> `a`] sccp_fold_property) >>
      asm_rewrite_tac[] >> simp[] >> metis_tac[]) >>
  simp[Abbr `m`] >> metis_tac[]
QED

Overload lit_consistent[local] = ``\f (lat:sccp_lattice).
  !v k w. lit_of f (Var v) k /\ const_lookup lat.sl_vals v = CL_Const w ==> w = k``

Triviality scfg_lit_defined:
  lit_of f (Var v) k ==>
  ?i op. fn_def_of f v i /\ i.inst_opcode = ASSIGN /\
         i.inst_operands = [op] /\ lit_of f op k
Proof
  simp[Once lit_of_cases]
QED

Triviality scfg_lit_join:
  lit_consistent f a /\ lit_consistent f b ==>
  lit_consistent f (sccp_join a b)
Proof
  simp[] >> strip_tac >> rpt gen_tac >> strip_tac >>
  fs[const_lookup_sccp_join] >>
  Cases_on `const_lookup a.sl_vals v` >>
  Cases_on `const_lookup b.sl_vals v` >>
  gvs[const_meet_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality scfg_lit_assignment:
  lit_of f op k /\ lit_consistent f a /\ const_eval_operand a.sl_vals op = CL_Const w ==>
  w = k
Proof
  Cases_on `op` >> simp[const_eval_operand_def, Once lit_of_cases] >>
  metis_tac[lit_of_rules]
QED

Triviality scfg_lit_transfer:
  MEM i (fn_insts f) /\ lit_consistent f lat ==>
  lit_consistent f (sccp_transfer_inst f i lat)
Proof
  simp[] >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM v i.inst_outputs`
  >- (drule scfg_lit_defined >> strip_tac >>
      `i = i'` by metis_tac[fn_def_of_def] >>
      Cases_on `lat.sl_executable` >>
      gvs[sccp_transfer_inst_def, fn_def_of_def, is_terminator_def,
          const_lookup_def, FLOOKUP_UPDATE]
      >- metis_tac[scfg_lit_assignment, const_lookup_def] >>
      metis_tac[]) >>
  fs[const_lookup_def, sccp_transfer_non_output_flookup] >> metis_tac[]
QED

Triviality scfg_lit_phi_fold:
  !instrs lat.
    EVERY (\i. MEM i (fn_insts f)) instrs /\ lit_consistent f lat ==>
    lit_consistent f (sccp_eval_phis_for_edge src vals instrs lat)
Proof
  Induct >> simp[sccp_eval_phis_for_edge_def] >>
  RULE_ASSUM_TAC (REWRITE_RULE [sccp_eval_phis_for_edge_def]) >>
  rpt gen_tac >> strip_tac >>
  qmatch_goalsub_abbrev_tac `FOLDL _ next instrs` >>
  qpat_x_assum `!a. _ ==> lit_consistent _ _` (qspec_then `next` mp_tac) >>
  simp[] >> strip_tac >>
  `lit_consistent f next` suffices_by metis_tac[] >>
  simp[Abbr `next`] >>
  IF_CASES_TAC >> asm_rewrite_tac[] >> CASE_TAC >> asm_rewrite_tac[] >>
  Cases_on `x` >> simp[] >>
  simp[const_lookup_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >> Cases_on `q = v` >> gvs[]
  >- (drule scfg_lit_defined >> strip_tac >>
      `MEM q h.inst_outputs` by
        (qpat_x_assum `sccp_eval_phi_for_edge _ _ _ = _` mp_tac >>
         simp[sccp_eval_phi_for_edge_def, AllCaseEqs()] >> rw[] >> simp[]) >>
      `h = i` by metis_tac[fn_def_of_def] >> gvs[]) >>
  metis_tac[const_lookup_def]
QED

Triviality scfg_lit_edge:
  lit_consistent f lat ==> lit_consistent f (sccp_edge_transfer f src dst lat)
Proof
  strip_tac >> simp[sccp_edge_transfer_def] >> IF_CASES_TAC
  >- simp[sccp_bottom_def, const_lookup_def] >>
  asm_rewrite_tac[] >>
  mp_tac (Q.SPECL [`case lookup_block dst f.fn_blocks of
                         NONE => [] | SOME bb => bb.bb_instructions`,
                  `lat with sl_targets := FEMPTY`]
          (Q.INST [`vals` |-> `lat.sl_vals`] scfg_lit_phi_fold)) >>
  impl_tac
  >- (Cases_on `lookup_block dst f.fn_blocks` >> simp[EVERY_MEM] >>
      metis_tac[MEM_fn_insts, lookup_block_MEM]) >>
  simp[]
QED

Theorem scfg_sccp_literal_subst:
  wf_function f /\ lit_of f op k ==>
  lit_of f (const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals op) k /\
  (const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals op = op \/
   const_subst_op (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals op = Lit k)
Proof
  strip_tac >>
  `lit_consistent f (df_at sccp_bottom (sccp_df_analyze f) b n)` by
    (mp_tac (Q.INST [`P` |-> `lit_consistent f`] sccp_analysis_property) >>
     BETA_TAC >> impl_tac
     >- (rpt conj_tac
         >- first_assum ACCEPT_TAC
         >- simp[sccp_bottom_def, const_lookup_def]
         >- simp[sccp_bottom_def, const_lookup_def]
         >- (rpt gen_tac >> strip_tac >> mp_tac scfg_lit_join >> asm_rewrite_tac[])
         >- (rpt gen_tac >> strip_tac >>
             mp_tac (Q.INST [`lat` |-> `a`, `src` |-> `x`, `dst` |-> `y`] scfg_lit_edge) >>
             asm_rewrite_tac[])
         >> rpt gen_tac >> strip_tac >>
            mp_tac (Q.INST [`lat` |-> `a`] scfg_lit_transfer) >> asm_rewrite_tac[]) >>
     disch_then (qspecl_then [`b`, `n`] ACCEPT_TAC)) >>
  Cases_on `op` >> simp[const_subst_op_def] >>
  CASE_TAC >> gvs[] >> simp[Once lit_of_cases] >> metis_tac[]
QED
