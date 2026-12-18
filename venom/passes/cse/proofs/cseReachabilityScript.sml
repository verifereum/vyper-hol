Theory cseReachability
Ancestors
  cfgReachability cseDefs cseSsaProps cseTransformProps
  passSharedDefs passSharedProps o1MakeSsaCfg
  cfgWf venomWf venomInst list pred_set While

Triviality single_pass_reachable:
  all_reachable fn ==> all_reachable (cse_single_pass cutoff fn)
Proof
  strip_tac >> irule cfg_preserves_all_reachable >>
  qexists_tac `fn` >> simp[cse_single_pass_cfg]
QED

Triviality iterate_reachable:
  !fn fn'. cse_iterate cutoff fn = SOME fn' ==>
           wf_function fn /\ all_reachable fn ==>
           wf_function fn' /\ all_reachable fn'
Proof
  simp[cse_iterate_def] >>
  ho_match_mp_tac OWHILE_IND >> simp_tac std_ss [BETA_THM] >>
  rpt strip_tac >> metis_tac[single_pass_reachable, cse_single_pass_preserves_wf_function]
QED

Triviality cleanup_reachable:
  wf_function fn /\ all_reachable fn ==>
  all_reachable (clear_nops_function fn)
Proof
  strip_tac >> irule cfg_preserves_all_reachable >> qexists_tac `fn` >>
  simp[clear_nops_preserves_entry_label] >>
  conj_tac
  >- (irule cfg_blocks_edges >>
      simp[clear_nops_function_def, MAP_MAP_o, combinTheory.o_DEF] >>
      irule MAP_CONG >> simp[] >> rpt strip_tac >>
      `bb_well_formed x` by metis_tac[wf_function_def] >>
      simp[clear_nops_succs, clear_nops_block_def]) >>
  simp[fn_labels_def, clear_nops_function_def, MAP_MAP_o, combinTheory.o_DEF,
       clear_nops_block_def]
QED

Theorem cse_preserves_all_reachable:
  wf_function fn /\ all_reachable fn ==> all_reachable (cse_function cutoff fn)
Proof
  strip_tac >> simp[cse_function_def] >>
  Cases_on `cse_iterate cutoff fn` >> simp[cleanup_reachable] >>
  metis_tac[iterate_reachable, cleanup_reachable]
QED
