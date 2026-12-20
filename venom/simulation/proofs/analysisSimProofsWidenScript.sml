(*
 * Analysis-Driven Simulation — Proofs (Part 3: Widen Correctness)
 *
 * Main theorem: df_analysis_pass_correct_widen_block_sim_proof
 *)

Theory analysisSimProofsWiden
Ancestors
  venomExecProofs analysisSimProofsSound analysisSimProofs analysisSimProofsBase analysisSimProofsCompare
  analysisSimDefs execEquivParamDefs dfAnalyzeProofs dfAnalyzeDefs
  dfAnalyzeWidenDefs
  passSimulationDefs passSimulationProofs execEquivParamProofs
  execEquivParamBase stateEquiv venomExecSemantics venomInst instIdxIndep
  venomState venomWf cfgAnalysisProps execEquivProofs
  list finite_map pred_set string
  passTransform

val widen_to_df_def = Define `
  widen_to_df (st : 'a df_widen_state) : 'a df_state =
    <| ds_inst := st.dws_inst; ds_boundary := st.dws_boundary |>`;

Triviality df_widen_at_eq_df_at:
  !bottom st lbl idx.
    df_widen_at bottom st lbl idx = df_at bottom (widen_to_df st) lbl idx
Proof
  rw[df_widen_at_def, df_at_def, widen_to_df_def]
QED

Triviality abt_widen_eq_abt:
  !bottom result f bb.
    analysis_block_transform_widen bottom result f bb =
    analysis_block_transform bottom (widen_to_df result) f bb
Proof
  rw[analysis_block_transform_widen_def, analysis_block_transform_def,
     df_widen_at_eq_df_at]
QED

Triviality aft_widen_eq_aft:
  !bottom result f fn.
    analysis_function_transform_widen bottom result f fn =
    analysis_function_transform bottom (widen_to_df result) f fn
Proof
  rw[analysis_function_transform_widen_def, analysis_function_transform_def,
     function_map_transform_def] >>
  AP_THM_TAC >> AP_TERM_TAC >>
  rw[FUN_EQ_THM, listTheory.MAP_EQ_f, abt_widen_eq_abt]
QED

(* Specialize the function before the execution arguments: backward matching
   otherwise leaves Metis to discover an existential function witness. *)
val widen_preserves_R_tac =
  mp_tac (Q.SPECL [`R_ok`, `R_term`, `fn`] run_block_preserves_R_helper) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`fuel`, `run_ctx`, `bb`, `s1`, `s2`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC;

val widen_state_inv_tac =
  qpat_assum `!s1 s2. R_ok s1 s2 /\ state_inv s1 ==> state_inv s2`
    (qspecl_then [`s1`, `s2`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC;

(* ===== Generic function-level correctness, parameterized by block sim =====
   All function-level widen theorems are derived from this single proof.
   The block_sim hypothesis abstracts how per-block simulation is established
   (e.g. via analysis_block_sim, analysis_inst_sim_block_sim_inv, etc.). *)
Theorem df_analysis_pass_correct_widen_block_sim_proof:
  !(R_ok : venom_state -> venom_state -> bool)
   (R_term : venom_state -> venom_state -> bool)
   (bottom : 'a) (result : 'a df_widen_state) fn
   (sound : 'a -> venom_state -> bool)
   (state_inv : venom_state -> bool)
   (f : 'a -> instruction -> instruction list).
    valid_state_rel R_ok R_term /\
    (!s1 s2 s3. R_ok s1 s2 /\ R_ok s2 s3 ==> R_ok s1 s3) /\
    (!s1 s2 s3. R_term s1 s2 /\ R_term s2 s3 ==> R_term s1 s3) /\
    (* Successor soundness - with state_inv *)
    (!bb fuel run_ctx s v.
       MEM bb fn.fn_blocks /\
       MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
       s.vs_inst_idx = 0 /\ s.vs_current_bb = bb.bb_label /\
       sound (df_widen_at bottom result bb.bb_label 0) s /\
       state_inv s /\
       run_block fuel run_ctx bb s = OK v ==>
       MEM v.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
       sound (df_widen_at bottom result v.vs_current_bb 0) v /\
       state_inv v) /\
    (* Block simulation - abstract *)
    (!bb fuel run_ctx s.
       MEM bb fn.fn_blocks /\
       MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
       lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
       s.vs_inst_idx = 0 /\ s.vs_current_bb = bb.bb_label /\
       sound (df_at bottom
         (widen_to_df result)
         bb.bb_label 0) s /\
       state_inv s ==>
       (?e. run_block fuel run_ctx bb s = Error e) \/
       lift_result R_ok R_term R_term (run_block fuel run_ctx bb s)
         (run_block fuel run_ctx
           (analysis_block_transform bottom
             (widen_to_df result) f bb)
           s)) /\
    wf_function fn /\
    fn_inst_wf fn /\
    (!v s1 s2. R_ok s1 s2 /\ sound v s1 ==> sound v s2) /\
    (!s1 s2. R_ok s1 s2 /\ state_inv s1 ==> state_inv s2) /\
    (!bb inst x.
       MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
       MEM (Var x) inst.inst_operands ==>
       !s1 s2. R_ok s1 s2 ==> lookup_var x s1 = lookup_var x s2)
  ==>
    !fuel ctx s.
      s.vs_inst_idx = 0 /\
      fn_entry_label fn = SOME s.vs_current_bb /\
      state_inv s /\
      sound (df_widen_at bottom result s.vs_current_bb 0) s ==>
      (?e. run_blocks fuel ctx fn s = Error e) \/
      lift_result R_ok R_term R_term (run_blocks fuel ctx fn s)
        (run_blocks fuel ctx
          (analysis_function_transform_widen bottom result f fn) s)
Proof
  simp_tac std_ss [LET_THM, aft_widen_eq_aft, df_widen_at_eq_df_at] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `cfg = cfg_analyze fn` >>
  qabbrev_tac `dresult = widen_to_df result` >>
  qabbrev_tac `bt = analysis_block_transform bottom dresult f` >>
  `!b. (bt b).bb_label = b.bb_label` by
    simp[Abbr `bt`, analysisSimProofsBaseTheory.abt_label] >>
  qsuff_tac
    `!fuel run_ctx s1 s2.
       R_ok s1 s2 /\ s1.vs_inst_idx = 0 /\
       MEM s1.vs_current_bb cfg.cfg_dfs_pre /\
       sound (df_at bottom dresult s1.vs_current_bb 0) s1 /\
       state_inv s1 ==>
       (?e. run_blocks fuel run_ctx fn s1 = Error e) \/
       lift_result R_ok R_term R_term (run_blocks fuel run_ctx fn s1)
         (run_blocks fuel run_ctx (function_map_transform bt fn) s2)`
  >- (
    rpt strip_tac >>
    first_x_assum (qspecl_then [`fuel`, `ctx`, `s`, `s`] mp_tac) >>
    impl_tac
    >- (rpt conj_tac
        >- (irule vsr_R_ok_refl >> metis_tac[])
        >- first_assum ACCEPT_TAC
        >- (fs[fn_entry_label_def, Abbr `cfg`] >>
            Cases_on `entry_block fn` >> gvs[] >>
            imp_res_tac cfgAnalysisPropsTheory.cfg_analyze_preorder_entry_first >>
            metis_tac[rich_listTheory.HEAD_MEM])
        >- first_assum ACCEPT_TAC
        >- first_assum ACCEPT_TAC)
    >> simp[analysis_function_transform_def])
  >>
  Induct_on `fuel`
  >- (simp[run_blocks_def, lift_result_def])
  >>
  rpt gen_tac >> strip_tac >>
  `s2.vs_inst_idx = 0 /\ s1.vs_current_bb = s2.vs_current_bb /\
   (s1.vs_halted <=> s2.vs_halted)` by
    metis_tac[vsr_R_ok_fields] >>
  ONCE_REWRITE_TAC[run_blocks_unfold] >>
  simp[function_map_transform_def, lookup_block_map_proof,
       analysisSimProofsBaseTheory.abt_label] >>
  Cases_on `lookup_block s2.vs_current_bb fn.fn_blocks`
  >- gvs[lift_result_def]
  >>
  rename1 `lookup_block _ _ = SOME bb` >>
  imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
  `bb.bb_label = s2.vs_current_bb` by (
    fs[lookup_block_def, FIND_def] >> Cases_on `z` >> gvs[] >>
    imp_res_tac
      (prove(``!n P (l:'a list) i x. INDEX_FIND n P l = SOME (i,x) ==> P x``,
        Induct_on `l` >> rw[INDEX_FIND_def] >>
        gvs[AllCaseEqs()] >> metis_tac[])) >> gvs[]) >>
  (* Normalize sound assumption: s1.vs_current_bb → s2.vs_current_bb
     (can't use gvs[] in widen context — times out with Abbrev) *)
  qpat_x_assum `sound (df_at bottom dresult s1.vs_current_bb 0) s1`
    (fn th =>
      qpat_assum `s1.vs_current_bb = s2.vs_current_bb`
        (fn eq => assume_tac (REWRITE_RULE [eq] th))) >>
  sg `sound (df_at bottom dresult bb.bb_label 0) s2`
  >- (qpat_x_assum `!v a b. R_ok a b /\ sound v a ==> sound v b`
      (fn th => irule th) >>
    qexists_tac `s1` >> simp[]) >>
  sg `state_inv s2`
  >- widen_state_inv_tac >>
  `lift_result R_ok R_term R_term (run_block fuel run_ctx bb s1)
                            (run_block fuel run_ctx bb s2)` by
    widen_preserves_R_tac >>
  (* Block sim - from hypothesis *)
  `(?e. run_block fuel run_ctx bb s2 = Error e) \/
   lift_result R_ok R_term R_term (run_block fuel run_ctx bb s2)
     (run_block fuel run_ctx (bt bb) s2)` by (
    qpat_x_assum `!bb fuel run_ctx s. MEM bb fn.fn_blocks /\ _ ==> _`
      (qspecl_then [`bb`, `fuel`, `run_ctx`, `s2`] mp_tac) >>
    simp_tac std_ss [Abbr `bt`, Abbr `dresult`, Abbr `cfg`] >>
    impl_tac >- gvs[] >> simp[]) >>
  Cases_on `?e. run_block fuel run_ctx bb s2 = Error e`
  >- (fs[] >> imp_res_tac lift_result_error_left >> gvs[])
  >>
  `lift_result R_ok R_term R_term (run_block fuel run_ctx bb s2)
                            (run_block fuel run_ctx (bt bb) s2)` by metis_tac[] >>
  `lift_result R_ok R_term R_term (run_block fuel run_ctx bb s1)
                            (run_block fuel run_ctx (bt bb) s2)` by (
    irule lift_result_trans_proof >>
    conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >>
    qexists_tac `run_block fuel run_ctx bb s2` >>
    conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum
    `lift_result R_ok R_term R_term (run_block fuel run_ctx bb s1)
       (run_block fuel run_ctx (bt bb) s2)` mp_tac >>
  (Cases_on `run_block fuel run_ctx bb s1` THEN_LT
   TRYALL (Cases_on `run_block fuel run_ctx (bt bb) s2`)) >>
  PURE_REWRITE_TAC[lift_result_def] >>
  simp_tac std_ss [] >> TRY strip_tac >>
  (ALL_TAC THEN_LT TRYALL
    (SIMP_TAC bool_ss
       [venomExecSemanticsTheory.exec_result_case_def,
        lift_result_def, venomExecSemanticsTheory.exec_result_distinct] >>
     TRY (first_assum ACCEPT_TAC))) >>
  (ALL_TAC THEN_LT TRYALL (rename1 `R_ok v1 v2`)) >>
  (ALL_TAC THEN_LT TRYALL
    (qpat_x_assum `run_block fuel run_ctx bb s1 = OK v1`
       (fn th => assume_tac th >> PURE_REWRITE_TAC[th]) >>
     qpat_x_assum `run_block fuel run_ctx (bt bb) s2 = OK v2`
       (fn th => assume_tac th >> PURE_REWRITE_TAC[th]))) >>
  (ALL_TAC THEN_LT TRYALL (simp[lift_result_def])) >>
  (ALL_TAC THEN_LT TRYALL (imp_res_tac run_block_OK_inst_idx_0)) >>
  (ALL_TAC THEN_LT TRYALL
    (`v1.vs_current_bb = v2.vs_current_bb` by
       metis_tac[vsr_R_ok_fields])) >>
  (ALL_TAC THEN_LT TRYALL
    (`MEM v1.vs_current_bb cfg.cfg_dfs_pre /\
      sound (df_at bottom dresult v1.vs_current_bb 0) v1 /\
      state_inv v1` by metis_tac[])) >>
  (ALL_TAC THEN_LT TRYALL
    (qpat_x_assum `run_block fuel run_ctx bb s2 = Error e`
       (fn err_th =>
         qpat_x_assum `~?e. run_block fuel run_ctx bb s2 = Error e`
           mp_tac >>
         PURE_REWRITE_TAC[err_th] >> simp[]))) >>
  (ALL_TAC THEN_LT TRYALL
    (qpat_x_assum `?e. run_block fuel run_ctx bb s2 = Error e`
       strip_assume_tac >>
     qpat_x_assum
       `lift_result R_ok R_term R_term
          (run_block fuel run_ctx bb s2) (OK v2)` mp_tac >>
     qpat_x_assum `run_block fuel run_ctx bb s2 = Error e`
       (fn err_th => PURE_REWRITE_TAC[err_th]) >>
     simp[lift_result_def])) >>
  (ALL_TAC THEN_LT TRYALL
    (qpat_x_assum `run_block fuel run_ctx bb s1 = OK v1`
       (fn th => assume_tac
         (MATCH_MP
           (Q.SPECL [`fuel`, `run_ctx`, `bb`, `s1`, `v1`]
             venomExecProofsTheory.run_block_OK_not_halted) th)))) >>
  (ALL_TAC THEN_LT TRYALL
    (qspecl_then [`R_ok`, `R_term`, `v1`, `v2`] mp_tac
       vsr_R_ok_halted >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac)) >>
  (ALL_TAC THEN_LT TRYALL
    (`~v2.vs_halted` by
       (qpat_x_assum `~v1.vs_halted` mp_tac >>
        qpat_x_assum `v1.vs_halted = v2.vs_halted` mp_tac >> simp[]) >>
     simp[])) >>
  (ALL_TAC THEN_LT TRYALL
    (REWRITE_TAC [GSYM function_map_transform_def] >>
     first_x_assum irule >> simp[] >>
     rpt conj_tac >> first_assum ACCEPT_TAC))
QED

(* ===== Prepend correctness ===== *)

Theorem df_analysis_pass_correct_block_sim:
  !(R_ok : venom_state -> venom_state -> bool)
   (R_term : venom_state -> venom_state -> bool)
   (bottom : 'a) join
   transfer edge_transfer ctx entry_val fn
   (sound : 'a -> venom_state -> bool)
   (state_inv : venom_state -> bool)
   (f : 'a -> instruction -> instruction list).
    let cfg = cfg_analyze fn in
    let bbs = fn.fn_blocks in
    let process = df_process_block Forward bottom join
                    transfer edge_transfer ctx entry_val cfg bbs in
    let result = df_analyze Forward bottom join
                   transfer edge_transfer ctx entry_val fn in
      valid_state_rel R_ok R_term /\
      (!s1 s2 s3. R_ok s1 s2 /\ R_ok s2 s3 ==> R_ok s1 s3) /\
      (!s1 s2 s3. R_term s1 s2 /\ R_term s2 s3 ==> R_term s1 s3) /\
      is_fixpoint process cfg.cfg_dfs_pre result /\
      (* Successor soundness — block-level *)
      (!bb fuel run_ctx s v.
         MEM bb fn.fn_blocks /\
         MEM bb.bb_label cfg.cfg_dfs_pre /\
         s.vs_inst_idx = 0 /\ s.vs_current_bb = bb.bb_label /\
         sound (df_at bottom result bb.bb_label 0) s /\
         state_inv s /\
         run_block fuel run_ctx bb s = OK v ==>
         MEM v.vs_current_bb cfg.cfg_dfs_pre /\
         sound (df_at bottom result v.vs_current_bb 0) v /\
         state_inv v) /\
      (* Block simulation — abstract *)
      (!bb fuel run_ctx s.
         MEM bb fn.fn_blocks /\
         MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
         lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
         s.vs_inst_idx = 0 /\ s.vs_current_bb = bb.bb_label /\
         sound (df_at bottom result bb.bb_label 0) s /\
         state_inv s ==>
         (?e. run_block fuel run_ctx bb s = Error e) \/
         lift_result R_ok R_term R_term (run_block fuel run_ctx bb s)
           (run_block fuel run_ctx
             (analysis_block_transform bottom result f bb) s)) /\
      wf_function fn /\
      fn_inst_wf fn /\
      (!v s1 s2. R_ok s1 s2 /\ sound v s1 ==> sound v s2) /\
      (!s1 s2. R_ok s1 s2 /\ state_inv s1 ==> state_inv s2) /\
      (!bb inst x.
         MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
         MEM (Var x) inst.inst_operands ==>
         !s1 s2. R_ok s1 s2 ==> lookup_var x s1 = lookup_var x s2)
    ==>
      !fuel ctx s.
        s.vs_inst_idx = 0 /\
        fn_entry_label fn = SOME s.vs_current_bb /\
        state_inv s /\
        sound (df_at bottom result s.vs_current_bb 0) s ==>
        (?e. run_blocks fuel ctx fn s = Error e) \/
        lift_result R_ok R_term R_term (run_blocks fuel ctx fn s)
          (run_blocks fuel ctx
            (analysis_function_transform bottom result f fn) s)
Proof
  simp_tac std_ss [LET_THM] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `result = df_analyze Forward bottom join transfer edge_transfer ctx entry_val fn` >>
  qabbrev_tac `wresult = <| dws_inst := result.ds_inst; dws_boundary := result.ds_boundary;
                            dws_entry := FEMPTY; dws_visits := FEMPTY |>` >>
  `widen_to_df wresult = result` by
    simp[Abbr `wresult`, widen_to_df_def, df_state_component_equality] >>
  mp_tac (Q.SPECL [`R_ok`, `R_term`, `bottom`, `wresult`, `fn`, `sound`, `state_inv`, `f`]
    df_analysis_pass_correct_widen_block_sim_proof) >>
  PURE_REWRITE_TAC[df_widen_at_eq_df_at, aft_widen_eq_aft] >>
  asm_rewrite_tac[]
QED
