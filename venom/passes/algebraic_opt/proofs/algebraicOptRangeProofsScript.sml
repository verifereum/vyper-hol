Theory algebraicOptRangeProofs
Ancestors
  rangeAnalysisDefs rangeAnalysisProofs algebraicOptDefs venomExecSemantics unitShapeDefs
  passSimulationDefs dfgAnalysisProps

(* Coincident JNZ targets select the true-edge refinement.  This is a
   computation boundary only, not a reachable-state soundness assertion. *)
Theorem ao_range_coincident_targets:
  lookup_block pred bbs = SOME bb /\
  ~NULL bb.bb_instructions /\
  LAST bb.bb_instructions = term /\
  term.inst_opcode = JNZ /\
  term.inst_operands = [cond; Label dst; Label dst] ==>
  range_branch_refine dfg bbs pred dst rs =
    range_apply_condition dfg ASSIGN_CHAIN_FUEL cond T rs
Proof
  strip_tac >> simp[range_branch_refine_def]
QED

Definition ao_range_edge_probe_def:
  ao_range_edge_probe = mk_raw_function "edge_probe"
    [<| bb_label := "entry"; bb_instructions :=
       [mk_inst 0 GT [Var "input"; Lit 5w] ["cond"];
        mk_inst 1 JNZ [Var "cond"; Label "dst"; Label "dst"] []] |>;
     <| bb_label := "dst"; bb_instructions :=
       [mk_inst 2 GT [Var "input"; Lit 5w] ["result"];
        mk_inst 3 STOP [] []] |>]
End


Theorem ao_range_probe_cfg:
  cfg_analyze ao_range_edge_probe =
    <| cfg_succs := FEMPTY |+ ("entry",[]) |+ ("dst",[])
                          |+ ("entry",["dst"]) |+ ("dst",[]);
       cfg_preds := FEMPTY |+ ("entry",[]) |+ ("dst",[])
                          |+ ("dst",["entry"]);
       cfg_reachable := FEMPTY |+ ("entry",T) |+ ("dst",T);
       cfg_dfs_post := ["dst";"entry"];
       cfg_dfs_pre := ["entry";"dst"] |>
Proof
  EVAL_TAC
QED

Theorem ao_range_probe_dfg:
  dfg_build_function ao_range_edge_probe =
    <| dfg_uses := FEMPTY
         |+ ("input",[mk_inst 2 GT [Var "input"; Lit 5w] ["result"]])
         |+ ("cond",[mk_inst 1 JNZ [Var "cond"; Label "dst"; Label "dst"] []])
         |+ ("input",[mk_inst 0 GT [Var "input"; Lit 5w] ["cond"];
                       mk_inst 2 GT [Var "input"; Lit 5w] ["result"]]);
       dfg_defs := FEMPTY
         |+ ("result",mk_inst 2 GT [Var "input"; Lit 5w] ["result"])
         |+ ("cond",mk_inst 0 GT [Var "input"; Lit 5w] ["cond"]);
       dfg_ids := FEMPTY
         |+ (3,mk_inst 3 STOP [] [])
         |+ (2,mk_inst 2 GT [Var "input"; Lit 5w] ["result"])
         |+ (1,mk_inst 1 JNZ [Var "cond"; Label "dst"; Label "dst"] [])
         |+ (0,mk_inst 0 GT [Var "input"; Lit 5w] ["cond"]) |>
Proof
  EVAL_TAC
QED

Definition ao_range_probe_process_def:
  ao_range_probe_process =
    df_process_block_widen Forward NONE range_join_opt range_widen_opt
      WIDEN_THRESHOLD range_transfer_opt range_edge_transfer_opt
      (dfg_build_function ao_range_edge_probe, ao_range_edge_probe.fn_blocks)
      (SOME ("entry",SOME FEMPTY)) (cfg_analyze ao_range_edge_probe)
      ao_range_edge_probe.fn_blocks
End

Definition ao_range_probe_initial_def:
  ao_range_probe_initial =
    <| dws_inst := FEMPTY;
       dws_boundary := FEMPTY |+ ("entry",NONE) |+ ("dst",NONE)
                             |+ ("entry",SOME FEMPTY);
       dws_entry := FEMPTY; dws_visits := FEMPTY |>
End

Definition ao_range_probe_first_def:
  ao_range_probe_first = ao_range_probe_initial with <|
      dws_boundary := ao_range_probe_initial.dws_boundary |+ ("entry",SOME FEMPTY);
      dws_entry := FEMPTY |+ ("entry",SOME FEMPTY);
      dws_visits := FEMPTY |+ ("entry",1) |>
End

Definition ao_range_probe_boundary_def:
  ao_range_probe_boundary = <|
    dws_inst := FEMPTY;
    dws_boundary := FEMPTY |+ ("entry",NONE) |+ ("dst",NONE)
      |+ ("entry",SOME FEMPTY)
      |+ ("dst",SOME (FEMPTY |+ ("result",VR_Range 0 1)));
    dws_entry := FEMPTY |+ ("entry",SOME FEMPTY) |+ ("dst",SOME FEMPTY);
    dws_visits := FEMPTY |+ ("entry",1) |+ ("dst",1) |>
End

Definition ao_range_probe_changed_def:
  ao_range_probe_changed lbl old new =
    (df_widen_boundary NONE new lbl <> df_widen_boundary NONE old lbl \/
     df_widen_entry NONE new lbl <> df_widen_entry NONE old lbl)
End

Theorem ao_range_probe_worklist_entry:
  wl_step ao_range_probe_changed ao_range_probe_process
    (cfg_succs_of (cfg_analyze ao_range_edge_probe))
    (["entry";"dst"],ao_range_probe_initial) =
    (["dst";"dst"],ao_range_probe_first)
Proof
  simp[worklistDefsTheory.wl_step_def,ao_range_probe_process_entry] >>
  rewrite_tac[ao_range_probe_cfg] >> EVAL_TAC
QED

Theorem ao_range_probe_worklist_dst:
  wl_step ao_range_probe_changed ao_range_probe_process
    (cfg_succs_of (cfg_analyze ao_range_edge_probe))
    (["dst";"dst"],ao_range_probe_first) =
    (["dst"],ao_range_probe_boundary)
Proof
  simp[worklistDefsTheory.wl_step_def,ao_range_probe_process_dst] >>
  rewrite_tac[ao_range_probe_cfg] >> EVAL_TAC
QED

Theorem ao_range_probe_worklist_stable:
  wl_step ao_range_probe_changed ao_range_probe_process
    (cfg_succs_of (cfg_analyze ao_range_edge_probe))
    (["dst"],ao_range_probe_boundary) = ([],ao_range_probe_boundary)
Proof
  simp[worklistDefsTheory.wl_step_def,ao_range_probe_process_dst_stable,
       ao_range_probe_changed_def]
QED

Theorem ao_range_probe_worklist:
  wl_iterate ao_range_probe_changed ao_range_probe_process
    (cfg_succs_of (cfg_analyze ao_range_edge_probe))
    ["entry";"dst"] ao_range_probe_initial = ([],ao_range_probe_boundary)
Proof
  rewrite_tac[worklistDefsTheory.wl_iterate_def] >>
  once_rewrite_tac[WhileTheory.WHILE] >>
  simp[ao_range_probe_worklist_entry] >>
  once_rewrite_tac[WhileTheory.WHILE] >>
  simp[ao_range_probe_worklist_dst] >>
  once_rewrite_tac[WhileTheory.WHILE] >>
  simp[ao_range_probe_worklist_stable] >>
  once_rewrite_tac[WhileTheory.WHILE] >> simp[]
QED

Theorem ao_range_probe_fold_entry:
  df_fold_block Forward
    (range_transfer_opt (dfg_build_function ao_range_edge_probe,
                         ao_range_edge_probe.fn_blocks)) "entry"
    [mk_inst 0 GT [Var "input";Lit 5w] ["cond"];
     mk_inst 1 JNZ [Var "cond";Label "dst";Label "dst"] []]
    (SOME FEMPTY) =
    (SOME (FEMPTY |+ ("cond",VR_Range 0 1)),
     FEMPTY |+ (("entry",0),SOME FEMPTY)
       |+ (("entry",1),SOME (FEMPTY |+ ("cond",VR_Range 0 1)))
       |+ (("entry",2),SOME (FEMPTY |+ ("cond",VR_Range 0 1))))
Proof
  rewrite_tac[ao_range_probe_dfg] >> EVAL_TAC >>
  simp[wordsTheory.dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  EVAL_TAC
QED

Theorem ao_range_probe_fold_dst:
  df_fold_block Forward
    (range_transfer_opt (dfg_build_function ao_range_edge_probe,
                         ao_range_edge_probe.fn_blocks)) "dst"
    [mk_inst 2 GT [Var "input";Lit 5w] ["result"];mk_inst 3 STOP [] []]
    (SOME FEMPTY) =
    (SOME (FEMPTY |+ ("result",VR_Range 0 1)),
     FEMPTY |+ (("dst",0),SOME FEMPTY)
       |+ (("dst",1),SOME (FEMPTY |+ ("result",VR_Range 0 1)))
       |+ (("dst",2),SOME (FEMPTY |+ ("result",VR_Range 0 1))))
Proof
  rewrite_tac[ao_range_probe_dfg] >> EVAL_TAC >>
  simp[wordsTheory.dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  EVAL_TAC
QED

Theorem ao_range_probe_population_inputs:
  cfg_preds_of (cfg_analyze ao_range_edge_probe) "entry" = [] /\
  cfg_preds_of (cfg_analyze ao_range_edge_probe) "dst" = ["entry"] /\
  lookup_block "entry" ao_range_edge_probe.fn_blocks =
    SOME <| bb_label := "entry"; bb_instructions :=
      [mk_inst 0 GT [Var "input";Lit 5w] ["cond"];
       mk_inst 1 JNZ [Var "cond";Label "dst";Label "dst"] []] |> /\
  lookup_block "dst" ao_range_edge_probe.fn_blocks =
    SOME <| bb_label := "dst"; bb_instructions :=
      [mk_inst 2 GT [Var "input";Lit 5w] ["result"];mk_inst 3 STOP [] []] |> /\
  df_widen_boundary NONE ao_range_probe_boundary "entry" = SOME FEMPTY /\
  df_widen_visits ao_range_probe_boundary "entry" = 1 /\
  df_widen_visits ao_range_probe_boundary "dst" = 1 /\
  1 < WIDEN_THRESHOLD
Proof
  rewrite_tac[ao_range_probe_cfg] >> EVAL_TAC
QED

Definition ao_range_probe_result_def:
  ao_range_probe_result = ao_range_probe_boundary with dws_inst :=
    FUNION
      (FEMPTY |+ (("dst",0),SOME FEMPTY)
        |+ (("dst",1),SOME (FEMPTY |+ ("result",VR_Range 0 1)))
        |+ (("dst",2),SOME (FEMPTY |+ ("result",VR_Range 0 1))))
      (FUNION
        (FEMPTY |+ (("entry",0),SOME FEMPTY)
          |+ (("entry",1),SOME (FEMPTY |+ ("cond",VR_Range 0 1)))
          |+ (("entry",2),SOME (FEMPTY |+ ("cond",VR_Range 0 1))))
        ao_range_probe_boundary.dws_inst)
End

Theorem ao_range_probe_analysis:
  range_analyze ao_range_edge_probe = ao_range_probe_result
Proof
  rewrite_tac[range_analyze_def,dfAnalyzeWidenDefsTheory.df_analyze_widen_def] >>
  simp[ao_range_probe_setup] >>
  rewrite_tac[GSYM ao_range_probe_process_def,
              GSYM ao_range_probe_changed_def] >>
  `(\lbl (old : range_state option df_widen_state) new.
      df_widen_boundary NONE new lbl = df_widen_boundary NONE old lbl ==>
      df_widen_entry NONE new lbl <> df_widen_entry NONE old lbl) =
    ao_range_probe_changed` by
    simp[FUN_EQ_THM,ao_range_probe_changed_def] >>
  asm_rewrite_tac[ao_range_probe_worklist] >>
  simp[ao_range_probe_population]
QED

Theorem ao_range_probe_input_query:
  range_get_range (range_analyze ao_range_edge_probe) "dst" 0 (Var "input") = VR_Top
Proof
  rewrite_tac[ao_range_probe_analysis] >> EVAL_TAC >>
  simp[finite_mapTheory.FLOOKUP_FUNION,finite_mapTheory.FLOOKUP_UPDATE,
       finite_mapTheory.FLOOKUP_EMPTY,range_unwrap_def]
QED

Theorem ao_range_probe_comparator:
  ao_opt_cmp_range (range_analyze ao_range_edge_probe) "dst" 0
    (mk_inst 2 GT [Var "input";Lit 5w] ["result"]) T F = NONE
Proof
  simp[ao_opt_cmp_range_def,venomInstTheory.mk_inst_def,
       ao_range_probe_input_query] >>
  simp[range_get_range_def,rangeEvalDefsTheory.eval_range_compare_def,
       valueRangeDefsTheory.vr_constant_def,
       valueRangeDefsTheory.vr_spans_sign_boundary_def,
       valueRangeDefsTheory.vr_bool_range_def]
QED

Definition ao_range_backedge_probe_def:
  ao_range_backedge_probe = mk_raw_function "backedge_probe"
    [<| bb_label := "entry"; bb_instructions :=
       [mk_inst 0 ASSIGN [Lit 7w] ["x"];mk_inst 1 JMP [Label "tail"] []] |>;
     <| bb_label := "tail"; bb_instructions :=
       [mk_inst 2 JMP [Label "entry"] []] |>]
End

Theorem ao_range_backedge_wf:
  wf_function ao_range_backedge_probe /\
  wf_ssa ao_range_backedge_probe /\
  fn_inst_wf ao_range_backedge_probe /\
  EVERY label_positions_ok (fn_insts ao_range_backedge_probe)
Proof
  rpt conj_tac
  >- EVAL_TAC
  >- (simp[venomWfTheory.wf_ssa_def,venomWfTheory.ssa_form_def,
           venomWfTheory.def_dominates_uses_def,ao_range_backedge_probe_def,
           venomInstTheory.mk_raw_function_def,venomInstTheory.mk_inst_def,
           venomInstTheory.fn_insts_def] >>
      rpt strip_tac >> gvs[listTheory.MEM] >> EVAL_TAC)
  >- EVAL_TAC
  >> EVAL_TAC
QED

Theorem ao_range_backedge_cfg:
  cfg_analyze ao_range_backedge_probe =
    <| cfg_succs := FEMPTY |+ ("entry",[]) |+ ("tail",[])
                          |+ ("entry",["tail"]) |+ ("tail",["entry"]);
       cfg_preds := FEMPTY |+ ("entry",[]) |+ ("tail",[])
                          |+ ("tail",["entry"]) |+ ("entry",["tail"]);
       cfg_reachable := FEMPTY |+ ("entry",T) |+ ("tail",T);
       cfg_dfs_post := ["tail";"entry"];
       cfg_dfs_pre := ["entry";"tail"] |>
Proof
  EVAL_TAC
QED

Theorem ao_range_backedge_dfg:
  dfg_build_function ao_range_backedge_probe =
    <| dfg_uses := FEMPTY;
       dfg_defs := FEMPTY |+ ("x",mk_inst 0 ASSIGN [Lit 7w] ["x"]);
       dfg_ids := FEMPTY |+ (2,mk_inst 2 JMP [Label "entry"] [])
         |+ (1,mk_inst 1 JMP [Label "tail"] [])
         |+ (0,mk_inst 0 ASSIGN [Lit 7w] ["x"]) |>
Proof
  EVAL_TAC
QED

Definition ao_range_backedge_process_def:
  ao_range_backedge_process =
    df_process_block_widen Forward NONE range_join_opt range_widen_opt
      WIDEN_THRESHOLD range_transfer_opt range_edge_transfer_opt
      (dfg_build_function ao_range_backedge_probe,ao_range_backedge_probe.fn_blocks)
      (SOME ("entry",SOME FEMPTY)) (cfg_analyze ao_range_backedge_probe)
      ao_range_backedge_probe.fn_blocks
End

Definition ao_range_backedge_initial_def:
  ao_range_backedge_initial =
    <| dws_inst := FEMPTY;
       dws_boundary := FEMPTY |+ ("entry",NONE) |+ ("tail",NONE)
                             |+ ("entry",SOME FEMPTY);
       dws_entry := FEMPTY; dws_visits := FEMPTY |>
End

Definition ao_range_backedge_boundary_def:
  ao_range_backedge_boundary = ao_range_backedge_initial with <|
    dws_boundary := ao_range_backedge_initial.dws_boundary |+ ("tail",SOME FEMPTY);
    dws_entry := FEMPTY |+ ("tail",SOME FEMPTY);
    dws_visits := FEMPTY |+ ("tail",1) |>
End

Definition ao_range_backedge_final_def:
  ao_range_backedge_final = <|
    dws_inst := FEMPTY;
    dws_boundary := FEMPTY |+ ("entry",NONE) |+ ("tail",NONE)
      |+ ("entry",SOME FEMPTY) |+ ("tail",SOME FEMPTY);
    dws_entry := FEMPTY |+ ("tail",SOME FEMPTY) |+ ("entry",SOME FEMPTY);
    dws_visits := FEMPTY |+ ("tail",1) |+ ("entry",1) |>
End

Theorem ao_range_backedge_steps:
  wl_step ao_range_probe_changed ao_range_backedge_process
    (cfg_succs_of (cfg_analyze ao_range_backedge_probe))
    (["entry";"tail"],ao_range_backedge_initial) = (["tail"],ao_range_backedge_initial) /\
  wl_step ao_range_probe_changed ao_range_backedge_process
    (cfg_succs_of (cfg_analyze ao_range_backedge_probe))
    (["tail"],ao_range_backedge_initial) = (["entry"],ao_range_backedge_boundary) /\
  wl_step ao_range_probe_changed ao_range_backedge_process
    (cfg_succs_of (cfg_analyze ao_range_backedge_probe))
    (["entry"],ao_range_backedge_boundary) = (["tail"],ao_range_backedge_final) /\
  wl_step ao_range_probe_changed ao_range_backedge_process
    (cfg_succs_of (cfg_analyze ao_range_backedge_probe))
    (["tail"],ao_range_backedge_final) = ([],ao_range_backedge_final)
Proof
  simp[worklistDefsTheory.wl_step_def,ao_range_backedge_first,ao_range_backedge_tail,
       ao_range_backedge_reentry,ao_range_backedge_tail_stable,ao_range_probe_changed_def] >>
  rewrite_tac[ao_range_backedge_cfg] >> EVAL_TAC
QED

Theorem ao_range_backedge_worklist:
  wl_iterate ao_range_probe_changed ao_range_backedge_process
    (cfg_succs_of (cfg_analyze ao_range_backedge_probe))
    ["entry";"tail"] ao_range_backedge_initial = ([],ao_range_backedge_final)
Proof
  rewrite_tac[worklistDefsTheory.wl_iterate_def] >>
  once_rewrite_tac[WhileTheory.WHILE] >> simp[ao_range_backedge_steps] >>
  once_rewrite_tac[WhileTheory.WHILE] >> simp[ao_range_backedge_steps] >>
  once_rewrite_tac[WhileTheory.WHILE] >> simp[ao_range_backedge_steps] >>
  once_rewrite_tac[WhileTheory.WHILE] >> simp[ao_range_backedge_steps] >>
  once_rewrite_tac[WhileTheory.WHILE] >> simp[]
QED

Theorem ao_range_backedge_folds:
  df_fold_block Forward
    (range_transfer_opt (dfg_build_function ao_range_backedge_probe,
                         ao_range_backedge_probe.fn_blocks)) "entry"
    [mk_inst 0 ASSIGN [Lit 7w] ["x"];mk_inst 1 JMP [Label "tail"] []]
    (SOME FEMPTY) =
    (SOME (FEMPTY |+ ("x",VR_Range 7 7)),
     FEMPTY |+ (("entry",0),SOME FEMPTY)
       |+ (("entry",1),SOME (FEMPTY |+ ("x",VR_Range 7 7)))
       |+ (("entry",2),SOME (FEMPTY |+ ("x",VR_Range 7 7)))) /\
  df_fold_block Forward
    (range_transfer_opt (dfg_build_function ao_range_backedge_probe,
                         ao_range_backedge_probe.fn_blocks)) "tail"
    [mk_inst 2 JMP [Label "entry"] []] (SOME FEMPTY) =
    (SOME FEMPTY,FEMPTY |+ (("tail",0),SOME FEMPTY) |+ (("tail",1),SOME FEMPTY))
Proof
  rewrite_tac[ao_range_backedge_dfg] >> EVAL_TAC >>
  simp[wordsTheory.word_msb_def,wordsTheory.dimword_def,
       wordsTheory.word_L_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  CONV_TAC (DEPTH_CONV wordsLib.WORD_CONV) >> EVAL_TAC
QED

Definition ao_range_backedge_result_def:
  ao_range_backedge_result = ao_range_backedge_final with dws_inst :=
    FUNION (FEMPTY |+ (("tail",0),SOME FEMPTY) |+ (("tail",1),SOME FEMPTY))
      (FUNION (FEMPTY |+ (("entry",0),SOME FEMPTY)
        |+ (("entry",1),SOME (FEMPTY |+ ("x",VR_Range 7 7)))
        |+ (("entry",2),SOME (FEMPTY |+ ("x",VR_Range 7 7)))) FEMPTY)
End

Theorem ao_range_backedge_analysis:
  range_analyze ao_range_backedge_probe = ao_range_backedge_result
Proof
  rewrite_tac[range_analyze_def,dfAnalyzeWidenDefsTheory.df_analyze_widen_def] >>
  simp[ao_range_backedge_setup] >>
  rewrite_tac[GSYM ao_range_backedge_process_def,GSYM ao_range_probe_changed_def] >>
  `(\lbl (old : range_state option df_widen_state) new.
      df_widen_boundary NONE new lbl = df_widen_boundary NONE old lbl ==>
      df_widen_entry NONE new lbl <> df_widen_entry NONE old lbl) =
    ao_range_probe_changed` by simp[FUN_EQ_THM,ao_range_probe_changed_def] >>
  asm_rewrite_tac[ao_range_backedge_worklist] >>
  simp[ao_range_backedge_population]
QED

Theorem ao_range_backedge_initial_cache:
  range_at_inst (range_analyze ao_range_backedge_probe) "entry" 0 = FEMPTY |+ ("x", VR_Range 7 7)
Proof
  rewrite_tac[ao_range_backedge_analysis] >> EVAL_TAC >>
  simp[finite_mapTheory.FLOOKUP_FUNION,finite_mapTheory.FLOOKUP_UPDATE,
       finite_mapTheory.FLOOKUP_EMPTY,range_unwrap_def]
QED

Theorem ao_range_join_sound[local]:
  !a b s. range_sound a s /\ range_sound b s ==>
    range_sound (range_join_opt a b) s
Proof
  Cases >> Cases >> simp[range_join_opt_def,range_sound_bottom] >>
  metis_tac[range_join_opt_some_sound_left,range_join_opt_some_sound_right,
            range_join_opt_def]
QED

Theorem ao_range_fold_join_sound:
  !xs acc s. range_sound acc s /\ EVERY (\x. range_sound x s) xs ==>
    range_sound (FOLDL range_join_opt acc xs) s
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >> irule ao_range_join_sound >> simp[]
QED

Theorem ao_range_widen_sound:
  !old new s. range_sound new s ==> range_sound (range_widen_opt old new) s
Proof
  Cases >> Cases >> simp[range_widen_opt_def,range_sound_bottom,range_sound_fempty] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs[range_sound_fempty]
QED

Theorem ao_range_computed_entry_sound:
  !edges seed (lbl:string) joined old (visits:num) threshold s.
    EVERY (\x. range_sound x s) edges /\
    (case seed of NONE => T | SOME (l,v) => l = lbl ==> range_sound v s) /\
    joined = (case edges of
      [] => (case seed of NONE => NONE | SOME (l,v) => if lbl = l then v else NONE)
    | _ => FOLDL range_join_opt NONE edges) ==>
    range_sound (if visits >= threshold then range_widen_opt old joined else joined) s
Proof
  rpt gen_tac >> strip_tac >>
  `range_sound joined s` by
    (Cases_on `edges`
     >- (Cases_on `seed` >> gvs[range_sound_bottom] >>
         PairCases_on `x` >> gvs[] >> IF_CASES_TAC >> gvs[range_sound_bottom])
     >> gvs[] >> irule ao_range_fold_join_sound >>
        simp[] >> irule ao_range_join_sound >> simp[range_sound_bottom]) >>
  IF_CASES_TAC >> simp[ao_range_widen_sound]
QED

Theorem ao_range_process_entry_sound:
  !transfer edge_transfer ctx cfg bbs threshold seed lbl st s q.
    (!p. range_sound (df_widen_entry NONE st p) s) /\
    EVERY (\nbr. range_sound
      (edge_transfer ctx nbr lbl (df_widen_boundary NONE st nbr)) s)
      (cfg_preds_of cfg lbl) /\
    (case seed of NONE => T | SOME (l,v) => l = lbl ==> range_sound v s) ==>
    range_sound (df_widen_entry NONE
      (df_process_block_widen Forward NONE range_join_opt range_widen_opt
        threshold transfer edge_transfer ctx seed cfg bbs lbl st) q) s
Proof
  rpt gen_tac >> strip_tac >>
  qmatch_asmsub_abbrev_tac `EVERY _ neighbors` >>
  qabbrev_tac `edges = MAP (\nbr.
    edge_transfer ctx nbr lbl (df_widen_boundary NONE st nbr)) neighbors` >>
  qabbrev_tac `joined = (case edges of
      [] => (case seed of NONE => NONE | SOME (l,v) => if lbl = l then v else NONE)
    | _ => FOLDL range_join_opt NONE edges)` >>
  qabbrev_tac `entry = if df_widen_visits st lbl >= threshold then
    range_widen_opt (df_widen_entry NONE st lbl) joined else joined` >>
  `range_sound entry s` by
    (simp[Abbr `entry`] >> irule ao_range_computed_entry_sound >>
     qexistsl_tac [`edges`,`lbl`,`seed`] >>
     simp[Abbr `joined`,Abbr `edges`,listTheory.EVERY_MAP]) >>
  rewrite_tac[Once dfAnalyzeWidenDefsTheory.df_process_block_widen_def] >>
  fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `neighbors = _` (fn th => rewrite_tac[GSYM th]) >>
  qpat_x_assum `edges = _` (fn th => rewrite_tac[GSYM th]) >>
  qpat_x_assum `joined = _` (fn th => rewrite_tac[GSYM th]) >>
  qpat_x_assum `entry = _` (fn th => rewrite_tac[GSYM th]) >>
  pairarg_tac >> simp[] >> IF_CASES_TAC >- simp[] >>
  simp[dfAnalyzeWidenDefsTheory.df_widen_entry_def,finite_mapTheory.FLOOKUP_UPDATE] >>
  Cases_on `q = lbl` >> simp[] >>
  first_x_assum (qspec_then `q` mp_tac) >>
  simp[dfAnalyzeWidenDefsTheory.df_widen_entry_def]
QED

(* External-input diagnostic: no instruction defines the branch operand. *)
Definition ao_range_external_probe_def:
  ao_range_external_probe = mk_raw_function "external_probe"
    [<| bb_label := "entry"; bb_instructions :=
       [mk_inst 0 JMP [Label "tail"] []] |>;
     <| bb_label := "tail"; bb_instructions :=
       [mk_inst 1 JNZ [Var "external";Label "done";Label "entry"] []] |>;
     <| bb_label := "done"; bb_instructions := [mk_inst 2 STOP [] []] |>]
End

Theorem ao_range_external_wf:
  wf_function ao_range_external_probe /\
  fn_inst_wf ao_range_external_probe /\
  EVERY label_positions_ok (fn_insts ao_range_external_probe)
Proof
  rpt conj_tac >> EVAL_TAC
QED

Theorem ao_range_external_not_ssa:
  ~wf_ssa ao_range_external_probe
Proof
  simp[venomWfTheory.wf_ssa_def,venomWfTheory.def_dominates_uses_def,
       ao_range_external_probe_def,venomInstTheory.mk_raw_function_def,
       venomInstTheory.mk_inst_def,venomWfTheory.def_available_at_def] >>
  EVAL_TAC >> simp[listTheory.MEM] >>
  qexistsl [`<| bb_label := "tail"; bb_instructions :=
    [mk_inst 1 JNZ [Var "external";Label "done";Label "entry"] []] |>`,
    `mk_inst 1 JNZ [Var "external";Label "done";Label "entry"] []`] >>
  simp[venomInstTheory.mk_inst_def] >>
  rpt gen_tac >> spose_not_then strip_assume_tac >>
  Cases_on `def_bb = <| bb_label := "entry"; bb_instructions :=
    [mk_inst 0 JMP [Label "tail"] []] |>` >>
  gvs[listTheory.MEM,venomInstTheory.mk_inst_def]
QED

Definition ao_range_outputs_def:
  ao_range_outputs fn = {v | ?inst. MEM inst (fn_insts fn) /\ MEM v inst.inst_outputs}
End

Theorem ao_range_operand_output:
  wf_ssa fn /\ MEM inst (fn_insts fn) /\ inst.inst_opcode <> PHI /\
  MEM (Var v) inst.inst_operands ==> v IN ao_range_outputs fn
Proof
  simp[venomWfTheory.wf_ssa_def,venomInstTheory.fn_insts_def,
       unitShapeDefsTheory.MEM_fn_insts_blocks_iff,listTheory.MEM_FLAT,listTheory.MEM_MAP,ao_range_outputs_def] >>
  rpt strip_tac >> gvs[] >>
  fs[venomWfTheory.def_dominates_uses_def] >>
  res_tac >> fs[venomWfTheory.def_available_at_def] >>
  metis_tac[]
QED

Theorem ao_range_supported_initial_sound:
  FDOM rs SUBSET ao_range_outputs fn /\
  (!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs ==>
    lookup_var x s = NONE) ==> in_range_state rs s.vs_vars
Proof
  rw[rangeEvalDefsTheory.in_range_state_def] >>
  `v IN FDOM rs` by metis_tac[finite_mapTheory.FLOOKUP_DEF,optionTheory.NOT_SOME_NONE] >>
  fs[pred_setTheory.SUBSET_DEF,ao_range_outputs_def,venomStateTheory.lookup_var_def] >>
  metis_tac[optionTheory.NOT_SOME_NONE]
QED

Definition ao_range_opt_support_def:
  (ao_range_opt_support outputs NONE = T) /\
  (ao_range_opt_support outputs (SOME rs) = (FDOM rs SUBSET outputs))
End

Theorem ao_range_write_support:
  FDOM rs SUBSET outputs /\ v IN outputs ==>
  FDOM (rs_write rs v r) SUBSET outputs
Proof
  rw[rangeEvalDefsTheory.rs_write_def] >>
  simp[finite_mapTheory.FDOM_DOMSUB,finite_mapTheory.FDOM_FUPDATE] >>
  ASM_SET_TAC[]
QED

Theorem ao_range_normalize_support:
  FDOM rs SUBSET outputs ==> FDOM (range_normalize rs) SUBSET outputs
Proof
  simp[range_normalize_def,finite_mapTheory.FDOM_DRESTRICT] >> SET_TAC[]
QED

Theorem ao_range_evaluate_support:
  MEM inst (fn_insts fn) /\ FDOM rs SUBSET ao_range_outputs fn ==>
  FDOM (range_evaluate_inst dfg inst rs) SUBSET ao_range_outputs fn
Proof
  strip_tac >> simp[range_evaluate_inst_def] >>
  Cases_on `inst.inst_outputs` >> simp[]
  >- (IF_CASES_TAC >> simp[]) >>
  rename1 `inst.inst_outputs = out::rest` >>
  Cases_on `rest` >> simp[] >>
  IF_CASES_TAC >> simp[finite_mapTheory.FDOM_DOMSUB]
  >- ASM_SET_TAC[] >>
  irule ao_range_write_support >> simp[] >>
  simp[ao_range_outputs_def] >> metis_tac[listTheory.MEM]
QED

Theorem ao_range_transfer_support:
  MEM inst (fn_insts fn) /\ ao_range_opt_support (ao_range_outputs fn) a ==>
  ao_range_opt_support (ao_range_outputs fn) (range_transfer_opt (dfg,bbs) inst a)
Proof
  Cases_on `a` >> simp[range_transfer_opt_def,ao_range_opt_support_def] >>
  metis_tac[ao_range_evaluate_support,finite_mapTheory.FDOM_FEMPTY,pred_setTheory.EMPTY_SUBSET]
QED

Theorem ao_range_iszero_support:
  FDOM rs SUBSET outputs /\ v IN outputs ==>
  FDOM (range_apply_iszero v truth rs) SUBSET outputs
Proof
  strip_tac >> simp[range_apply_iszero_def] >>
  Cases_on `truth` >> simp[ao_range_write_support] >>
  Cases_on `rs_lookup rs v` >> simp[] >>
  rpt IF_CASES_TAC >> simp[ao_range_write_support]
QED

Theorem ao_range_narrow_support:
  FDOM rs SUBSET outputs /\ v IN outputs ==>
  FDOM (range_narrow_var rs v bound op truth lo hi side) SUBSET outputs
Proof
  strip_tac >> simp[range_narrow_var_def] >>
  rpt IF_CASES_TAC >> simp[ao_range_write_support]
QED

Theorem ao_range_eq_support:
  FDOM rs SUBSET outputs /\
  (!v. (lhs = Var v \/ rhs = Var v) ==> v IN outputs) ==>
  FDOM (range_apply_eq lhs rhs truth rs) SUBSET outputs
Proof
  strip_tac >> Cases_on `truth` >> simp[range_apply_eq_def] >>
  Cases_on `lhs` >> Cases_on `rhs` >> simp[] >>
  rpt (irule ao_range_write_support >> simp[]) >> metis_tac[]
QED

Theorem ao_range_compare_support:
  FDOM rs SUBSET outputs /\
  (!v. (lhs = Var v \/ rhs = Var v) ==> v IN outputs) ==>
  FDOM (range_apply_compare op lhs rhs truth rs) SUBSET outputs
Proof
  strip_tac >> Cases_on `lhs` >> Cases_on `rhs` >>
  simp[range_apply_compare_def] >> rpt IF_CASES_TAC >>
  metis_tac[ao_range_narrow_support]
QED

Theorem ao_range_condition_support:
  !fuel op truth rs.
  wf_ssa fn /\ FDOM rs SUBSET ao_range_outputs fn ==>
  FDOM (range_apply_condition (dfg_build_function fn) fuel op truth rs)
    SUBSET ao_range_outputs fn
Proof
  Induct_on `fuel` >- simp[range_apply_condition_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `op` >>
  simp[range_apply_condition_def] >>
  rename1 `dfg_get_def (dfg_build_function fn) v` >>
  Cases_on `dfg_get_def (dfg_build_function fn) v` >> simp[] >>
  rename1 `dfg_get_def (dfg_build_function fn) v = SOME inst` >>
  drule dfgAnalysisPropsTheory.dfg_build_function_correct >> strip_tac >>
  IF_CASES_TAC
  >- (Cases_on `inst.inst_operands` >> simp[] >>
      rename1 `inst.inst_operands = inner::rest` >> Cases_on `rest` >> simp[]) >>
  IF_CASES_TAC
  >- (Cases_on `inst.inst_operands` >> simp[] >>
      rename1 `inst.inst_operands = inner::rest` >> Cases_on `rest` >> simp[] >>
      Cases_on `inner` >> simp[] >> irule ao_range_iszero_support >>
      simp[] >> irule ao_range_operand_output >>
      simp[] >> qexists `inst` >> simp[]) >>
  IF_CASES_TAC
  >- (Cases_on `inst.inst_operands` >> simp[] >>
      rename1 `inst.inst_operands = lhs::rest` >> Cases_on `rest` >> simp[] >>
      rename1 `inst.inst_operands = lhs::rhs::rest` >> Cases_on `rest` >> simp[] >>
      irule ao_range_eq_support >> simp[] >> rpt strip_tac >>
      irule ao_range_operand_output >> simp[] >> qexists `inst` >> simp[]) >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  rename1 `inst.inst_operands = lhs::rest` >> Cases_on `rest` >> simp[] >>
  rename1 `inst.inst_operands = lhs::rhs::rest` >> Cases_on `rest` >> simp[] >>
  irule ao_range_compare_support >> simp[] >> rpt strip_tac >>
  irule ao_range_operand_output >> simp[] >> qexists `inst` >> simp[] >>
  gvs[]
QED

Theorem ao_range_branch_support:
  wf_ssa fn /\ FDOM rs SUBSET ao_range_outputs fn ==>
  FDOM (range_branch_refine (dfg_build_function fn) bbs pred succ rs)
    SUBSET ao_range_outputs fn
Proof
  strip_tac >> simp[range_branch_refine_def] >>
  Cases_on `lookup_block pred bbs` >> simp[] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  rename1 `LAST bb.bb_instructions` >>
  Cases_on `(LAST bb.bb_instructions).inst_operands` >> simp[] >>
  rename1 `(LAST bb.bb_instructions).inst_operands = cond::rest` >>
  Cases_on `rest` >> simp[] >>
  rename1 `(LAST bb.bb_instructions).inst_operands = cond::yes::rest` >>
  Cases_on `rest` >- (Cases_on `yes` >> simp[]) >> simp[] >>
  rename1 `(LAST bb.bb_instructions).inst_operands = cond::yes::no::rest` >>
  Cases_on `rest` >> simp[] >> Cases_on `yes` >> Cases_on `no` >> simp[] >>
  rpt IF_CASES_TAC >> metis_tac[ao_range_condition_support]
QED

Definition ao_range_cache_support_def:
  ao_range_cache_support outputs st <=>
    (!k v. FLOOKUP st.dws_boundary k = SOME v ==> ao_range_opt_support outputs v) /\
    (!k v. FLOOKUP st.dws_entry k = SOME v ==> ao_range_opt_support outputs v) /\
    (!k v. FLOOKUP st.dws_inst k = SOME v ==> ao_range_opt_support outputs v)
End

Theorem ao_range_analyze_support:
  wf_ssa fn ==> ao_range_cache_support (ao_range_outputs fn) (range_analyze fn)
Proof
  strip_tac >>
  simp[range_analyze_def,dfAnalyzeWidenDefsTheory.df_analyze_widen_def] >>
  irule ao_range_population_support >> simp[] >>
  drule ao_range_worklist_support >>
  Cases_on `fn_entry_label fn` >> simp[ao_range_opt_support_def]
QED

Theorem ao_range_at_inst_support:
  wf_ssa fn ==>
  FDOM (range_at_inst (range_analyze fn) lbl idx) SUBSET ao_range_outputs fn
Proof
  strip_tac >> drule ao_range_analyze_support >>
  simp[ao_range_cache_support_def,range_at_inst_def,
       dfAnalyzeWidenDefsTheory.df_widen_at_def] >> strip_tac >>
  Cases_on `FLOOKUP (range_analyze fn).dws_inst (lbl,idx)` >>
  simp[range_unwrap_def] >>
  rename1 `FLOOKUP _ _ = SOME value` >>
  `ao_range_opt_support (ao_range_outputs fn) value` by metis_tac[] >>
  Cases_on `value` >> gvs[ao_range_opt_support_def,range_unwrap_def]
QED

Theorem ao_range_at_inst_initial_sound:
  wf_ssa fn /\
  (!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs ==>
     lookup_var x s = NONE) ==>
  in_range_state (range_at_inst (range_analyze fn) lbl idx) s.vs_vars
Proof
  strip_tac >> irule ao_range_supported_initial_sound >>
  metis_tac[ao_range_at_inst_support]
QED

Theorem ao_range_step_sound:
  wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  SUC idx <= LENGTH bb.bb_instructions /\
  in_range_state (range_at_inst (range_analyze fn) lbl idx) s.vs_vars /\
  step_inst fuel ctx (EL idx bb.bb_instructions) s = OK s' ==>
  in_range_state (range_at_inst (range_analyze fn) lbl (SUC idx)) s'.vs_vars
Proof
  strip_tac >> drule_all rangeAnalysisProofsTheory.range_intra_transfer >>
  simp[range_at_inst_def] >> strip_tac >>
  Cases_on `df_widen_at NONE (range_analyze fn) lbl idx` >>
  gvs[range_at_inst_def,range_transfer_opt_def,range_unwrap_def] >>
  irule rangeAnalysisProofsTheory.per_inst_range_sound >> metis_tac[]
QED

Theorem ao_range_eval_operand_sound:
  in_range_state (range_at_inst ra lbl idx) s.vs_vars /\
  eval_operand op s = SOME w ==>
  in_range (range_get_range ra lbl idx op) w
Proof
  strip_tac >> irule rangeAnalysisProofsTheory.range_get_range_sound >>
  conj_tac
  >- (Cases_on `op` >> gvs[venomStateTheory.eval_operand_def]) >>
  qexists `s.vs_vars` >> simp[] >>
  Cases_on `op` >> gvs[venomStateTheory.eval_operand_def,venomStateTheory.lookup_var_def]
QED

(* Freshly defined inputs separate successor refinement from SSA input availability. *)
Definition ao_range_defined_probe_def:
  ao_range_defined_probe op = mk_raw_function "defined_probe"
    [<| bb_label := "entry"; bb_instructions :=
       [mk_inst 0 CALLDATALOAD [Lit 0w] ["input"];
        mk_inst 1 op (if op = ISZERO then [Var "input"] else [Var "input"; Lit 0w]) ["cond"];
        mk_inst 2 JNZ [Var "cond"; Label "dst"; Label "dst"] []] |>;
     <| bb_label := "dst"; bb_instructions :=
       [mk_inst 3 EQ [Var "input"; Lit 0w] ["result"];
        mk_inst 4 STOP [] []] |>]
End

Theorem ao_range_defined_probe_structural_audit:
  !op. MEM op [EQ; ISZERO; SLT] ==>
    wf_function (ao_range_defined_probe op) /\
    wf_ssa (ao_range_defined_probe op) /\
    fn_inst_wf (ao_range_defined_probe op) /\
    ~EVERY label_positions_ok (fn_insts (ao_range_defined_probe op))
Proof
  gen_tac >> strip_tac >>
  qabbrev_tac `f = ao_range_defined_probe op` >>
  `fn_entry_label f = SOME "entry"` by (unabbrev_all_tac >> EVAL_TAC) >>
  `fn_cfg_edge f "entry" "dst"` by
    (simp[venomWfTheory.fn_cfg_edge_def] >>
     qexists_tac `HD f.fn_blocks` >> unabbrev_all_tac >> EVAL_TAC) >>
  `!lbl. MEM lbl ["entry";"dst"] ==> fn_reachable f lbl` by
    (simp[listTheory.MEM,venomWfTheory.fn_reachable_def] >>
     rpt strip_tac >> gvs[] >>
     metis_tac[relationTheory.RTC_REFL,relationTheory.RTC_SINGLE]) >>
  `!lbl. MEM lbl ["entry";"dst"] ==> fn_dominates f "entry" lbl` by
    (rpt strip_tac >> simp[venomWfTheory.fn_dominates_def] >>
     rpt strip_tac >> Cases_on `path` >> gvs[]) >>
  rpt conj_tac
  >- (unabbrev_all_tac >> gvs[listTheory.MEM] >> EVAL_TAC)
  >- (simp[venomWfTheory.wf_ssa_def] >> conj_tac
      >- (unabbrev_all_tac >> gvs[listTheory.MEM] >> EVAL_TAC) >>
      qabbrev_tac `b = HD f.fn_blocks` >>
      qabbrev_tac `d = EL 1 f.fn_blocks` >>
      `f.fn_blocks = [b;d]` by (unabbrev_all_tac >> EVAL_TAC) >>
      `b.bb_label = "entry" /\ d.bb_label = "dst"` by
        (unabbrev_all_tac >> EVAL_TAC) >>
      `b.bb_instructions =
        [mk_inst 0 CALLDATALOAD [Lit 0w] ["input"];
         mk_inst 1 op (if op = ISZERO then [Var "input"] else [Var "input";Lit 0w]) ["cond"];
         mk_inst 2 JNZ [Var "cond";Label "dst";Label "dst"] []] /\
       d.bb_instructions =
        [mk_inst 3 EQ [Var "input";Lit 0w] ["result"];mk_inst 4 STOP [] []]` by
        (unabbrev_all_tac >> EVAL_TAC) >>
      `b <> d` by (strip_tac >> gvs[]) >>
      simp[venomWfTheory.def_dominates_uses_def,listTheory.MEM] >>
      rpt strip_tac >> gvs[listTheory.MEM,venomInstTheory.mk_inst_def] >>
      simp[venomWfTheory.def_available_at_def] >>
      qexists_tac `b` >>
      simp[listTheory.MEM] >>
      simp[RIGHT_AND_OVER_OR,LEFT_AND_OVER_OR,EXISTS_OR_THM,listTheory.MEM]
      >> qmatch_goalsub_abbrev_tac
           `?i j. i < j /\ j < 3 /\ EL i insts = prod /\ EL j insts = use` >>
      qexistsl [`prod.inst_id`,`use.inst_id`] >>
      simp[Abbr `prod`,Abbr `use`,Abbr `insts`] >> EVAL_TAC)
  >- (unabbrev_all_tac >> gvs[listTheory.MEM] >> EVAL_TAC)
  >> (unabbrev_all_tac >> gvs[listTheory.MEM] >> EVAL_TAC)
QED
Theorem ao_range_source_jnz_distinct:
  !fn inst c t f.
    EVERY label_positions_ok (fn_insts fn) /\
    MEM inst (fn_insts fn) /\
    inst.inst_opcode = JNZ /\
    inst.inst_operands = [c;Label t;Label f] ==> t <> f
Proof
  rpt strip_tac >>
  `label_positions_ok inst` by gvs[listTheory.EVERY_MEM] >>
  gvs[unitShapeDefsTheory.label_positions_ok_def]
QED
