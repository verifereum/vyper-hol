(* SCCP fixpoint, transfer soundness, and instruction simulation lemmas. *)

Theory sccpProofsBase
Ancestors
  venomExecProofs venomFnInstsProofs instIdxIndep sccpDefs sccpSound sccpConvergence
  analysisSimDefs analysisSimProps analysisSimProofsBase
  passSimulationDefs passSimulationProps
  venomWf venomExecSemantics venomInst venomInstProps venomExecProps venomState
  dfAnalyzeDefs dfAnalyzeProps
  cfgAnalysisProps cfgDefs
  passSharedDefs passSharedProps
  stateEquiv stateEquivProps
  execEquivParamBase execEquivParamProps
  finite_map worklistDefs worklistProps worklistPendingProofs
  list passSharedSubst
  passTransform
Libs
  pairLib BasicProvers

Definition cx_fn_def:
  cx_fn = mk_raw_function "test_fn"
    [basic_block "entry"
       [instruction 0 ASSERT [Lit 1w] [];
        instruction 1 STOP [] []]]
End

(* ===== Fixpoint helpers ===== *)

val _ = delsimps ["is_fixpoint_def"];

Triviality sccp_initial_boundary[local]:
  df_boundary sccp_bottom (init_df_state sccp_bottom labels) lbl = sccp_bottom
Proof
  simp[df_boundary_def, init_df_state_def] >>
  CASE_TAC >> simp[] >> imp_res_tac dfAnalyzeProofsTheory.foldl_fempty_val >> simp[]
QED

Triviality sccp_join_bottom_bottom[local]:
  sccp_join sccp_bottom sccp_bottom = sccp_bottom
Proof
  simp[sccp_join_def, sccp_bottom_def, FMAP_MAP2_FEMPTY]
QED

Triviality sccp_fold_initial_edges[local]:
  FOLDL sccp_join sccp_bottom (MAP (\src. sccp_edge_transfer fn src lbl sccp_bottom) predecessors)
  = sccp_bottom
Proof
  `!src. sccp_edge_transfer fn src lbl sccp_bottom = sccp_bottom` by
    simp[sccp_edge_transfer_def, sccp_bottom_def] >>
  simp[] >> Induct_on `predecessors` >> simp[sccp_join_bottom_bottom]
QED

Triviality sccp_fold_inactive[local]:
  !instrs idx im.
    FST (df_fold_forward (sccp_transfer_inst fn) lbl instrs idx sccp_bottom im) =
    sccp_bottom
Proof
  Induct >> simp[df_fold_forward_def] >> rpt gen_tac >>
  `sccp_transfer_inst fn h sccp_bottom = sccp_bottom` by
    simp[sccp_transfer_inst_def, sccp_bottom_def] >>
  simp[]
QED

Triviality sccp_process_initial[local]:
  fn_entry_label fn <> SOME lbl ==>
  df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
    sccp_edge_transfer fn
    (OPTION_MAP (\lbl. (lbl,sccp_bottom with sl_executable := T)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks lbl (init_df_state sccp_bottom (fn_labels fn)) =
  init_df_state sccp_bottom (fn_labels fn)
Proof
  strip_tac >>
  `sccp_joined fn (init_df_state sccp_bottom (fn_labels fn)) lbl = sccp_bottom` by
    (simp[sccp_joined_def, sccp_initial_boundary] >>
     Cases_on `fn_entry_label fn` >> gvs[] >>
     mp_tac (Q.INST [`fn` |-> `fn`, `lbl` |-> `lbl`,
       `predecessors` |-> `cfg_preds_of (cfg_analyze fn) lbl`] sccp_fold_initial_edges) >>
     CASE_TAC >> simp[]) >>
  simp_tac std_ss [sccp_process_eq, LET_THM] >> simp[] >> pairarg_tac >> simp[] >>
  `!instrs. FST (df_fold_block Forward (sccp_transfer_inst fn) lbl instrs
      sccp_bottom) = sccp_bottom` by simp[df_fold_block_def, sccp_fold_inactive] >>
  qpat_x_assum `!instrs. _` (qspec_then
    `case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions`
    mp_tac) >>
  fs[sccp_initial_boundary, sccp_join_bottom_bottom] >>
  simp[sccp_join_bottom_bottom]
QED

Triviality sccp_is_fixpoint[local]:
  !fn. wf_function fn ==>
    is_fixpoint
      (df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
         sccp_edge_transfer fn
         (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
         (cfg_analyze fn) fn.fn_blocks)
      (cfg_analyze fn).cfg_dfs_pre
      (sccp_df_analyze fn)
Proof
  gen_tac >> strip_tac >>
  rewrite_tac[sccp_analysis_worklist] >>
  irule dfAnalyzeProofsTheory.is_fixpoint_populate >>
  qmatch_goalsub_abbrev_tac `is_fixpoint process _ _` >>
  qabbrev_tac `deps = cfg_succs_of (cfg_analyze fn)` >>
  qabbrev_tac `changed = \lbl old new.
    df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl` >>
  qabbrev_tac `queue = case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]` >>
  qabbrev_tac `initial = init_df_state sccp_bottom (fn_labels fn)` >>
  `(?n. FST (FUNPOW (wl_step changed process deps) n (queue,initial)) = []) /\
   WHILE (\p. FST p <> []) (sccp_worklist_step fn) (queue,initial) =
     wl_iterate changed process deps queue initial` by
    (mp_tac (Q.SPECL [`fn`, `process`, `queue`, `initial`,
      `wl_iterate changed process deps queue initial`] sccp_worklist_converges) >>
     simp[Abbr `process`, Abbr `changed`, Abbr `deps`, Abbr `queue`, Abbr `initial`]) >>
  `wl_deps_complete changed process deps` by (
    simp[Abbr `process`, Abbr `changed`, Abbr `deps`] >>
    irule (SIMP_RULE std_ss [LET_THM, direction_case_def]
      (Q.SPEC `Forward` dfAnalyzePropsTheory.df_process_deps_complete)) >>
    simp[sccp_join_absorption, cfg_edge_symmetry_uncond]) >>
  qpat_assum `WHILE _ _ _ = _` (fn th => REWRITE_TAC [th]) >>
  qspecl_then [`changed`, `process`, `deps`, `(cfg_analyze fn).cfg_dfs_pre`, `queue`, `initial`]
    mp_tac (Q.GENL [`changed`, `process`, `deps`, `labels`, `wl`, `st`]
      wl_iterate_fixpoint_pending) >>
  impl_tac >- (
    rpt conj_tac
    >- simp[Abbr `changed`, Abbr `process`,
            SIMP_RULE std_ss [LET_THM] dfAnalyzeProofsTheory.df_process_changed_equiv]
    >- first_assum ACCEPT_TAC
    >- (rpt strip_tac >>
        qspecl_then [`fn`, `l`] mp_tac (Q.GENL [`fn`, `lbl`] sccp_process_initial) >>
        Cases_on `fn_entry_label fn` >>
        fs[Abbr `queue`, Abbr `initial`, Abbr `process`])
    >> qexists_tac `n` >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Triviality sccp_fold_df_at[local]:
  !fn lbl bb fv im.
    wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
    df_fold_block Forward (sccp_transfer_inst fn) lbl bb.bb_instructions
      (sccp_joined fn (sccp_df_analyze fn) lbl) = (fv,im) ==>
    df_at sccp_bottom (sccp_df_analyze fn) lbl 0 =
      sccp_joined fn (sccp_df_analyze fn) lbl /\
    df_at sccp_bottom (sccp_df_analyze fn) lbl (LENGTH bb.bb_instructions) = fv /\
    !idx. idx < LENGTH bb.bb_instructions ==>
      df_at sccp_bottom (sccp_df_analyze fn) lbl (SUC idx) =
      sccp_transfer_inst fn (EL idx bb.bb_instructions)
        (df_at sccp_bottom (sccp_df_analyze fn) lbl idx)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all sccp_analysis_fold_submap >>
  qpat_assum `df_fold_block _ _ _ _ _ = _` (fn th => REWRITE_TAC [th, pairTheory.SND]) >>
  strip_tac >>
  `!i v. FLOOKUP im (lbl,i) = SOME v ==>
      df_at sccp_bottom (sccp_df_analyze fn) lbl i = v` by
    (rw[df_at_def] >> fs[SUBMAP_FLOOKUP_EQN] >> res_tac >> simp[]) >>
  qpat_x_assum `df_fold_block _ _ _ _ _ = _`
    (mp_tac o REWRITE_RULE [df_fold_block_def, dfAnalyzeDefsTheory.direction_case_def]) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [] o
    MATCH_MP dfAnalyzeProofsTheory.df_fold_forward_at) >>
  `!i. i <= LENGTH bb.bb_instructions ==>
     df_at sccp_bottom (sccp_df_analyze fn) lbl i = THE (FLOOKUP im (lbl,i))` by
    (Cases >> fs[] >> rpt strip_tac >> res_tac >> fs[]) >>
  res_tac >> simp[] >> rpt strip_tac >> res_tac >> fs[]
QED

(* At the dataflow fixpoint, each intra-block transfer step equals
   sccp_transfer_inst applied to the instruction and prior lattice state.
   Requires wf_function and label in cfg_dfs_pre. *)
Theorem sccp_intra_fwd:
  !fn lbl bb idx.
    wf_function fn /\
    MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
    lookup_block lbl fn.fn_blocks = SOME bb /\
    SUC idx <= LENGTH bb.bb_instructions ==>
    df_at sccp_bottom (sccp_df_analyze fn) lbl (SUC idx) =
      sccp_transfer_inst fn (EL idx bb.bb_instructions)
        (df_at sccp_bottom (sccp_df_analyze fn) lbl idx)
Proof
  rpt strip_tac >>
  Cases_on `df_fold_block Forward (sccp_transfer_inst fn) lbl bb.bb_instructions
    (sccp_joined fn (sccp_df_analyze fn) lbl)` >>
  drule_all sccp_fold_df_at >> simp[]
QED

(* Inter-block transfer at fixpoint for SCCP *)
Theorem sccp_inter_fwd:
  !fn lbl bb.
    wf_function fn /\
    MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
    lookup_block lbl fn.fn_blocks = SOME bb ==>
    df_at sccp_bottom (sccp_df_analyze fn) lbl 0 =
      sccp_joined fn (sccp_df_analyze fn) lbl
Proof
  rpt strip_tac >>
  Cases_on `df_fold_block Forward (sccp_transfer_inst fn) lbl bb.bb_instructions
    (sccp_joined fn (sccp_df_analyze fn) lbl)` >>
  drule_all sccp_fold_df_at >> simp[]
QED

(* Boundary fixpoint at fixpoint for SCCP *)
Theorem sccp_boundary_fixpoint:
  !fn lbl bb.
    wf_function fn /\
    MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
    lookup_block lbl fn.fn_blocks = SOME bb ==>
    df_boundary sccp_bottom (sccp_df_analyze fn) lbl =
      sccp_join (df_boundary sccp_bottom (sccp_df_analyze fn) lbl)
                (df_at sccp_bottom (sccp_df_analyze fn) lbl
                   (LENGTH bb.bb_instructions))
Proof
  rpt strip_tac >>
  Cases_on `df_fold_block Forward (sccp_transfer_inst fn) lbl bb.bb_instructions
    (sccp_joined fn (sccp_df_analyze fn) lbl)` >>
  drule_all sccp_fold_df_at >> strip_tac >> simp[] >>
  drule sccp_is_fixpoint >> simp[is_fixpoint_def] >>
  disch_then (qspec_then `lbl` mp_tac) >> simp[] >>
  simp_tac std_ss [sccp_process_eq, LET_THM] >> fs[] >>
  IF_CASES_TAC >> fs[df_state_component_equality] >>
  strip_tac >>
  qpat_x_assum `_ |+ (_,_) = _`
    (mp_tac o AP_TERM ``\(m:string |-> sccp_lattice). FLOOKUP m lbl``) >>
  simp[FLOOKUP_UPDATE] >>
  fs[df_boundary_def] >> CASE_TAC >> fs[]
QED

(* ===== Conditional const_sound ===== *)

(* cond_const_sound: const_sound restricted to variables in FDOM.
   This is the right cross-block invariant for SCCP because the analysis
   may have CL_Const for variables not yet defined on the actual execution
   path (due to optimistic join). *)
Definition cond_const_sound_def:
  cond_const_sound st s <=>
    !x c. FLOOKUP st x = SOME (CL_Const c) /\ x IN FDOM s.vs_vars ==>
           FLOOKUP s.vs_vars x = SOME c
End

(* PHI output predicate: x is a PHI output variable in block lbl *)
Definition is_phi_output_of_block_def:
  is_phi_output_of_block bbs lbl x <=>
    ?bb inst. lookup_block lbl bbs = SOME bb /\
              MEM inst bb.bb_instructions /\
              inst.inst_opcode = PHI /\
              MEM x inst.inst_outputs
End

(* ===== Per-block simulation from cond_const_sound ===== *)

(* Bridge strategy: restrict lattice to FDOM, giving const_sound,
   then show sccp_inst agrees on the restriction for operand vars. *)

(* DRESTRICT preserves const_lookup for vars in the restriction domain *)
Triviality const_lookup_drestrict[local]:
  !st fdom x. x IN fdom ==>
    const_lookup (DRESTRICT st fdom) x = const_lookup st x
Proof
  rw[const_lookup_def, FLOOKUP_DRESTRICT]
QED

(* const_eval_operand agrees on DRESTRICT for vars in fdom *)
Triviality const_eval_operand_drestrict[local]:
  !st fdom op. (!x. op = Var x ==> x IN fdom) ==>
    const_eval_operand (DRESTRICT st fdom) op = const_eval_operand st op
Proof
  Cases_on `op` >>
  simp[const_eval_operand_def, const_lookup_drestrict]
QED

(* cond_const_sound + DRESTRICT = const_sound *)
Triviality cond_const_sound_drestrict[local]:
  !st s. cond_const_sound st s ==>
    const_sound (DRESTRICT st (FDOM s.vs_vars)) s
Proof
  rw[const_sound_def, cond_const_sound_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> gvs[] >>
  first_x_assum irule >> simp[flookup_thm]
QED

(* const_eval_ops agrees on DRESTRICT for Var ops in fdom *)
Triviality const_eval_ops_drestrict[local]:
  !st fdom ops. EVERY (\op. !x. op = Var x ==> x IN fdom) ops ==>
    const_eval_ops (DRESTRICT st fdom) ops = const_eval_ops st ops
Proof
  Induct_on `ops` >> simp[const_eval_ops_def] >>
  rpt strip_tac >> fs[const_eval_operand_drestrict] >>
  BasicProvers.every_case_tac >> gvs[]
QED

(* const_try_fold agrees on DRESTRICT *)
Triviality const_try_fold_drestrict[local]:
  !opcode st fdom ops. EVERY (\op. !x. op = Var x ==> x IN fdom) ops ==>
    const_try_fold opcode (DRESTRICT st fdom) ops =
    const_try_fold opcode st ops
Proof
  rpt strip_tac >> simp[const_try_fold_def] >>
  `const_eval_ops (DRESTRICT st fdom) ops = const_eval_ops st ops`
    suffices_by simp[] >>
  irule const_eval_ops_drestrict >> simp[]
QED

(* sccp_inst depends on lattice only through MAP (const_subst_op st) *)
Triviality sccp_inst_subst_eq[local]:
  !st1 st2 inst.
    MAP (const_subst_op st1) inst.inst_operands =
    MAP (const_subst_op st2) inst.inst_operands ==>
    sccp_inst st1 inst = sccp_inst st2 inst
Proof
  rpt strip_tac >> simp[sccp_inst_def, LET_THM]
QED

(* Lattice agreement on operand vars implies sccp_inst agreement *)
Triviality sccp_inst_operand_agree[local]:
  !st1 st2 inst.
    (!x. MEM (Var x) inst.inst_operands ==>
         const_lookup st1 x = const_lookup st2 x) ==>
    sccp_inst st1 inst = sccp_inst st2 inst
Proof
  rpt strip_tac >>
  match_mp_tac sccp_inst_subst_eq >>
  match_mp_tac listTheory.MAP_CONG >> simp[] >>
  rpt strip_tac >> Cases_on `x` >> simp[const_subst_op_def]
QED

(* sccp_inst preserves step_inst when cond_const_sound holds and all Var
   operands are defined in the state. Bridges cond_const_sound to
   const_sound via DRESTRICT. *)
Theorem sccp_inst_step_correct_cond:
  !st fuel ctx inst s.
    cond_const_sound st s /\ inst_wf inst /\
    (!x. MEM (Var x) inst.inst_operands ==> x IN FDOM s.vs_vars) ==>
    step_inst fuel ctx (sccp_inst st inst) s =
    step_inst fuel ctx inst s
Proof
  rpt strip_tac >>
  `const_sound (DRESTRICT st (FDOM s.vs_vars)) s` by
    metis_tac[cond_const_sound_drestrict] >>
  `step_inst fuel ctx (sccp_inst (DRESTRICT st (FDOM s.vs_vars)) inst) s =
   step_inst fuel ctx inst s` by
    metis_tac[sccp_inst_step_correct] >>
  `sccp_inst (DRESTRICT st (FDOM s.vs_vars)) inst = sccp_inst st inst` by (
    match_mp_tac sccp_inst_operand_agree >>
    rpt strip_tac >> simp[const_lookup_def, FLOOKUP_DRESTRICT] >>
    res_tac) >>
  gvs[]
QED

(* ===== inst_transform_structural for SCCP ===== *)

(* sccp_inst preserves terminators, INVOKE, and non-terminator structure.
   Reproved here because sccp_inst_structural is LOCAL in sccpSoundTheory. *)
Triviality sccp_inst_structural[local]:
  inst_transform_structural (\lat inst. [sccp_inst lat.sl_vals inst])
Proof
  simp[inst_transform_structural_def] >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> simp[sccp_inst_def, LET_THM] >>
  IF_CASES_TAC >> simp[] >>
  BasicProvers.every_case_tac >> simp[] >>
  gvs[is_terminator_def, mk_nop_inst_def]
QED

Theorem sccp_inst_is_terminator:
  !st inst. is_terminator (sccp_inst st inst).inst_opcode =
            is_terminator inst.inst_opcode
Proof
  rpt gen_tac >> simp[sccp_inst_def, LET_THM] >>
  IF_CASES_TAC >> simp[] >>
  BasicProvers.every_case_tac >> simp[] >>
  gvs[is_terminator_def, mk_nop_inst_def]
QED

(* ===== Helpers for cond_const_sound step_inst preservation ===== *)

(* eval_operands SOME implies all operands evaluate *)
Triviality eval_operands_mem[local]:
  !ops s vs. eval_operands ops s = SOME vs ==>
    !op. MEM op ops ==> eval_operand op s <> NONE
Proof
  Induct >> simp[eval_operands_def] >> rpt gen_tac >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  rpt strip_tac >> gvs[] >> res_tac
QED

(* exec_*_eval: each exec helper returns OK only when operands evaluate *)
val staged_top_case_fs_tac =
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[] >>
  TRY BasicProvers.TOP_CASE_TAC >> fs[];

(* For NOP, exec_read0, STOP, SINK, INVALID: step_inst_base ignores operands *)
Triviality exec_read0_ops_irrel[local]:
  !f inst ops s.
    exec_read0 f (inst with inst_operands := ops) s = exec_read0 f inst s
Proof
  rw[exec_read0_def]
QED

(* These opcodes never inspect operands. Cache just their proved dispatch
   equations; do not unfold the full semantics or use the global simpset. *)
val ops_irrel_dispatch = let
  val rules = CONJUNCTS step_inst_base_opcode_eqs
  fun key th = rhs (fst (dest_imp (concl (SPEC_ALL th))))
  val projection_ss = bool_ss ++ rewrites
    [instruction_accfupds, combinTheory.K_THM, exec_read0_ops_irrel,
     exec_gas_inst_operands]
  fun selected opc =
    (opc, projection_ss ++ rewrites
      [valOf (List.find (fn th => aconv (key th) opc) rules)])
in
  map selected [``NOP``, ``STOP``, ``SINK``, ``INVALID``,
    ``CALLER``, ``ADDRESS``, ``CALLVALUE``, ``GAS``, ``GASLIMIT``,
    ``ORIGIN``, ``GASPRICE``, ``COINBASE``, ``TIMESTAMP``, ``NUMBER``,
    ``PREVRANDAO``, ``CHAINID``, ``SELFBALANCE``, ``BASEFEE``,
    ``BLOBBASEFEE``, ``CALLDATASIZE``, ``RETURNDATASIZE``, ``CODESIZE``,
    ``MEMTOP``]
end;

val ops_irrel_tac =
  qpat_assum `inst.inst_opcode = _` (fn eq =>
    simp_tac (#2 (valOf (List.find
      (fn (opc, _) => aconv opc (rhs (concl eq))) ops_irrel_dispatch)))
      [eq]);

(* step_inst_base_nonerr_var_fdom: imported from venomExecPropsTheory *)

(* INVOKE case: if step_inst returns non-Error, all Var operands are in FDOM *)
Triviality invoke_nonerr_var_fdom[local]:
  !fuel ctx inst s x.
    inst.inst_opcode = INVOKE /\
    (!e. step_inst fuel ctx inst s <> Error e) /\
    MEM (Var x) inst.inst_operands ==>
    x IN FDOM s.vs_vars
Proof
  rpt strip_tac >>
  (* Extract: step_inst returns some non-Error result *)
  Cases_on `step_inst fuel ctx inst s` >> gvs[] >>
  (* Now have step_inst ... = OK/Halt/Abort/IntRet *)
  gvs[Once step_inst_def, decode_invoke_def, AllCaseEqs()] >>
  imp_res_tac eval_operands_mem >>
  fs[eval_operand_def, lookup_var_def, flookup_thm]
QED

(* Combined: step_inst non-Error => Var operands in FDOM.
   For non-NOP/PHI/exec_read0 opcodes, if step_inst doesn't error,
   all Var operands must have been evaluated successfully. *)
Triviality step_inst_nonerr_var_fdom[local]:
  !fuel ctx inst s x.
    (!e. step_inst fuel ctx inst s <> Error e) /\
    ~MEM inst.inst_opcode [NOP; PHI; STOP; SINK; INVALID;
      CALLER; ADDRESS; CALLVALUE; GAS; GASLIMIT;
      ORIGIN; GASPRICE; COINBASE; TIMESTAMP; NUMBER; PREVRANDAO; CHAINID;
      SELFBALANCE; BASEFEE; BLOBBASEFEE; CALLDATASIZE; RETURNDATASIZE;
      CODESIZE; MEMTOP] /\
    inst_wf inst /\ MEM (Var x) inst.inst_operands ==>
    x IN FDOM s.vs_vars
Proof
  rpt strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE` >- metis_tac[invoke_nonerr_var_fdom] >>
  irule step_inst_base_nonerr_var_fdom >>
  fs[MEM] >> metis_tac[step_inst_non_invoke]
QED

(* ===== Transfer soundness for cond_const_sound ===== *)

(* Helper: if lookup_var is preserved and x in new FDOM, then x in old FDOM *)
Triviality lookup_var_preserves_fdom[local]:
  !x s s'.
    lookup_var x s' = lookup_var x s /\
    x IN FDOM s'.vs_vars ==>
    x IN FDOM s.vs_vars
Proof
  rpt strip_tac >> spose_not_then assume_tac >>
  `FLOOKUP s.vs_vars x = NONE` by metis_tac[flookup_thm] >>
  `FLOOKUP s'.vs_vars x = NONE` by fs[lookup_var_def] >>
  `x NOTIN FDOM s'.vs_vars` by metis_tac[flookup_thm] >>
  fs[]
QED

(* Helper: cond_const_sound preserved through single-output update *)
Triviality cond_const_sound_single_output[local]:
  !st fuel ctx inst s s' out cv.
    cond_const_sound st s /\
    step_inst fuel ctx inst s = OK s' /\
    ~is_terminator inst.inst_opcode /\
    inst.inst_outputs = [out] /\
    (!c. cv = CL_Const c ==> FLOOKUP s'.vs_vars out = SOME c) ==>
    cond_const_sound (st |+ (out, cv)) s'
Proof
  rpt strip_tac >> rw[cond_const_sound_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >> Cases_on `x = out` >> gvs[] >>
  `lookup_var x s' = lookup_var x s` by (
    irule step_preserves_non_output_vars >>
    qexistsl_tac [`ctx`, `fuel`, `inst`] >> simp[MEM]) >>
  `x IN FDOM s.vs_vars` by (
    spose_not_then assume_tac >>
    `FLOOKUP s.vs_vars x = NONE` by metis_tac[flookup_thm] >>
    `FLOOKUP s'.vs_vars x = NONE` by fs[lookup_var_def] >>
    `x NOTIN FDOM s'.vs_vars` by metis_tac[flookup_thm] >>
    fs[]) >>
  fs[cond_const_sound_def, lookup_var_def]
QED

(* Helper: terminators preserve cond_const_sound *)
Triviality cond_const_sound_after_terminator[local]:
  !lat fuel ctx inst s s'.
    cond_const_sound lat.sl_vals s /\
    is_terminator inst.inst_opcode /\
    step_inst fuel ctx inst s = OK s' ==>
    cond_const_sound lat.sl_vals s'
Proof
  rpt strip_tac >> fs[cond_const_sound_def] >> rpt strip_tac >>
  `lookup_var x s' = lookup_var x s`
    by metis_tac[step_terminator_preserves_vars] >>
  `x IN FDOM s.vs_vars` by metis_tac[lookup_var_preserves_fdom] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  fs[lookup_var_def]
QED

(* Helper: no-output non-terminator preserves cond_const_sound *)
Triviality cond_const_sound_no_outputs[local]:
  !st fuel ctx inst s s'.
    cond_const_sound st s /\
    inst.inst_outputs = [] /\
    ~is_terminator inst.inst_opcode /\
    step_inst fuel ctx inst s = OK s' ==>
    cond_const_sound st s'
Proof
  rpt strip_tac >> fs[cond_const_sound_def] >> rpt strip_tac >>
  `lookup_var x s' = lookup_var x s` by (
    irule step_preserves_non_output_vars >> metis_tac[MEM]) >>
  `x IN FDOM s.vs_vars` by metis_tac[lookup_var_preserves_fdom] >>
  metis_tac[lookup_var_def]
QED

(* FOLDL of |+ CL_Bottom: members get SOME CL_Bottom,
   non-members preserve FLOOKUP *)
Theorem foldl_fupdate_bottom:
  !outs l x.
    (MEM x outs ==>
      FLOOKUP (FOLDL (\m v. m |+ (v, CL_Bottom)) l outs) x = SOME CL_Bottom) /\
    (~MEM x outs ==>
      FLOOKUP (FOLDL (\m v. m |+ (v, CL_Bottom)) l outs) x = FLOOKUP l x)
Proof
  Induct >> simp[FOLDL, FLOOKUP_UPDATE] >>
  rpt gen_tac >> strip_tac >> Cases_on `x = h` >> gvs[]
  >- (Cases_on `MEM h outs` >> gvs[FLOOKUP_UPDATE])
QED

(* Helper: FOLDL CL_Bottom preserves cond_const_sound after step *)
Triviality cond_const_sound_after_step_bottom[local]:
  !st fuel ctx inst s s'.
    cond_const_sound st s /\
    ~is_terminator inst.inst_opcode /\
    step_inst fuel ctx inst s = OK s' ==>
    cond_const_sound
      (FOLDL (\l v. l |+ (v, CL_Bottom)) st inst.inst_outputs) s'
Proof
  rpt strip_tac >>
  fs[cond_const_sound_def] >> rpt strip_tac >>
  Cases_on `MEM x inst.inst_outputs`
  >- (imp_res_tac (cj 1 foldl_fupdate_bottom) >> gvs[])
  >>
  imp_res_tac (cj 2 foldl_fupdate_bottom) >> gvs[] >>
  `lookup_var x s' = lookup_var x s` by (
    irule step_preserves_non_output_vars >> metis_tac[MEM]) >>
  `x IN FDOM s.vs_vars` by metis_tac[lookup_var_preserves_fdom] >>
  metis_tac[lookup_var_def]
QED

(* Helper: const_eval_operand soundness for cond_const_sound *)
Triviality cond_const_eval_operand_sound[local]:
  !st s op c.
    cond_const_sound st s /\ const_eval_operand st op = CL_Const c /\
    eval_operand op s <> NONE ==>
    eval_operand op s = SOME c
Proof
  rpt strip_tac >> Cases_on `op` >>
  gvs[const_eval_operand_def, const_lookup_def, eval_operand_def,
      lookup_var_def] >>
  Cases_on `FLOOKUP st s'` >> gvs[] >>
  fs[cond_const_sound_def] >>
  first_x_assum irule >>
  Cases_on `FLOOKUP s.vs_vars s'` >> gvs[flookup_thm]
QED

(* Bridge: cond_const_sound + step OK + foldable ⇒ FLOOKUP result *)
Triviality cond_const_try_fold_sound[local]:
  !st s fuel ctx inst out c s'.
    cond_const_sound st s /\
    const_try_fold inst.inst_opcode st inst.inst_operands = CL_Const c /\
    is_sccp_foldable inst.inst_opcode /\
    inst_wf inst /\
    inst.inst_outputs = [out] /\
    step_inst fuel ctx inst s = OK s' ==>
    FLOOKUP s'.vs_vars out = SOME c
Proof
  rpt strip_tac >>
  `!x. MEM (Var x) inst.inst_operands ==> x IN FDOM s.vs_vars` by (
    rpt strip_tac >> irule step_inst_nonerr_var_fdom >>
    qexistsl_tac [`ctx`, `fuel`, `inst`] >> simp[] >>
    simp[MEM] >> Cases_on `inst.inst_opcode` >>
    gvs[is_sccp_foldable_def]) >>
  `const_sound (DRESTRICT st (FDOM s.vs_vars)) s` by
    metis_tac[cond_const_sound_drestrict] >>
  `const_try_fold inst.inst_opcode (DRESTRICT st (FDOM s.vs_vars))
     inst.inst_operands = CL_Const c` by (
    `EVERY (\op. !x. op = Var x ==> x IN FDOM s.vs_vars) inst.inst_operands`
      by (simp[EVERY_MEM] >> rpt strip_tac >> gvs[]) >>
    metis_tac[const_try_fold_drestrict]) >>
  irule const_try_fold_sound >> metis_tac[]
QED

Theorem sccp_transfer_executable:
  (sccp_transfer_inst fn inst lat).sl_executable = lat.sl_executable
Proof
  simp[sccp_transfer_inst_def] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  Cases_on `inst.inst_outputs` >> simp[] >>
  IF_CASES_TAC >> every_case_tac >> simp[]
QED

(* sccp_transfer_inst preserves cond_const_sound through each step *)
Theorem sccp_transfer_sound_cond:
  !fn. transfer_sound_wf
         (\lat s. lat.sl_executable ==> cond_const_sound lat.sl_vals s)
         sccp_transfer_inst fn
Proof
  simp[transfer_sound_wf_def] >> rpt strip_tac >>
  rename1 `step_inst fuel run_ctx inst s = OK s_next` >>
  reverse (Cases_on `lat.sl_executable`)
  >- fs[sccp_transfer_inst_def] >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (simp[sccp_transfer_terminator_vals] >>
      metis_tac[cond_const_sound_after_terminator]) >>
  drule step_inst_ok_imp_not_phi >> strip_tac >>
  `cond_const_sound (FOLDL (\l v. l |+ (v,CL_Bottom))
      lat.sl_vals inst.inst_outputs) s_next` by
    (irule cond_const_sound_after_step_bottom >> metis_tac[]) >>
  reverse (Cases_on `inst.inst_outputs`)
  >- (rename1 `inst.inst_outputs = out::outs` >>
      Cases_on `inst.inst_opcode = ASSIGN`
      >- (Cases_on `outs`
          >- (Cases_on `inst.inst_operands` >> fs[sccp_transfer_inst_def] >>
              rename1 `inst.inst_operands = src::ops` >>
              Cases_on `ops` >> fs[] >>
              irule cond_const_sound_single_output >> simp[] >>
              rpt strip_tac
              >- (imp_res_tac step_assign_result >>
                  `eval_operand src s <> NONE` by gvs[] >>
                  drule_all cond_const_eval_operand_sound >> strip_tac >>
                  gvs[update_var_def, FLOOKUP_UPDATE]) >>
              metis_tac[]) >>
          simp[sccp_transfer_inst_def] >> every_case_tac >> fs[]) >>
      Cases_on `outs` >> fs[sccp_transfer_inst_def] >>
      Cases_on `is_sccp_foldable inst.inst_opcode` >> simp[] >>
      irule cond_const_sound_single_output >> simp[] >>
      metis_tac[cond_const_try_fold_sound]) >>
  simp[sccp_transfer_inst_def] >>
  metis_tac[cond_const_sound_no_outputs]
QED

(* ===== FDOM tracking through FOLDL |+ CL_Bottom ===== *)

Triviality foldl_fupdate_fdom[local]:
  !outs lat y. MEM y outs \/ y IN FDOM lat ==>
    y IN FDOM (FOLDL (\l v. l |+ (v, CL_Bottom)) lat outs)
Proof
  Induct >> simp[] >> rpt strip_tac >> gvs[]
QED

Triviality foldl_bottom_not_top[local]:
  !outs lat x.
    (MEM x outs \/
     (x IN FDOM lat /\ FLOOKUP lat x <> SOME CL_Top)) ==>
    FLOOKUP (FOLDL (\l v. l |+ (v, CL_Bottom)) lat outs) x <> SOME CL_Top
Proof
  Induct >> simp[] >> rpt strip_tac >>
  (first_x_assum (qspecl_then [`lat |+ (h, CL_Bottom)`, `x`] mp_tac) >>
   impl_tac >- (Cases_on `x = h` >>
     gvs[FLOOKUP_UPDATE, FDOM_FUPDATE]) >>
   gvs[])
QED

(* ===== FDOM/non-CL_Top tracking through sccp_transfer_inst ===== *)

(* Transfer adds outputs to FDOM *)
Triviality sccp_transfer_outputs_in_fdom[local]:
  !fn inst lat y. lat.sl_executable /\ MEM y inst.inst_outputs /\
    ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> PHI ==>
    y IN FDOM (sccp_transfer_inst fn inst lat).sl_vals
Proof
  rpt strip_tac >> gvs[sccp_transfer_inst_def] >>
  Cases_on `inst.inst_outputs` >> gvs[] >>
  Cases_on `inst.inst_opcode = ASSIGN` >> gvs[] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[FDOM_FUPDATE] >>
  irule foldl_fupdate_fdom >> simp[]
QED

(* FOLDL |+ Bottom preserves FLOOKUP for non-members *)
Triviality foldl_fupdate_bottom_non_mem[local]:
  !outs lat x. ~MEM x outs ==>
    FLOOKUP (FOLDL (\l v. l |+ (v, CL_Bottom)) lat outs) x = FLOOKUP lat x
Proof
  Induct >> simp[FLOOKUP_UPDATE]
QED

(* sccp_transfer_inst preserves FLOOKUP for non-output variables *)
Theorem sccp_transfer_non_output_flookup:
  !fn inst lat x. ~MEM x inst.inst_outputs ==>
    FLOOKUP (sccp_transfer_inst fn inst lat).sl_vals x =
    FLOOKUP lat.sl_vals x
Proof
  rpt strip_tac >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[sccp_transfer_terminator_vals] >>
  simp[sccp_transfer_inst_def] >> IF_CASES_TAC >> simp[] >>
  Cases_on `inst.inst_outputs` >> fs[] >>
  Cases_on `inst.inst_opcode = ASSIGN` >> fs[] >>
  every_case_tac >> fs[FLOOKUP_UPDATE, foldl_fupdate_bottom_non_mem]
QED

(* Transfer writes non-CL_Top for output variables when operands are non-CL_Top.
   Terminators leave sl_vals unchanged. PHIs are evaluated on incoming edges. *)
(* Helper: const_eval_operand is not CL_Top when Var operands are in FDOM
   with non-CL_Top values *)
Triviality const_eval_operand_not_top[local]:
  !st op. (!v. op = Var v ==> v IN FDOM st /\ FLOOKUP st v <> SOME CL_Top) ==>
          const_eval_operand st op <> CL_Top
Proof
  rpt gen_tac \\ Cases_on `op`
  \\ simp[const_eval_operand_def, const_lookup_def]
  \\ strip_tac \\ Cases_on `FLOOKUP st s` \\ gvs[flookup_thm]
QED

(* Helper: const_eval_ops never returns EvalTop when all Var operands are
   in FDOM with non-CL_Top values *)
Triviality const_eval_ops_not_top[local]:
  !st ops. (!v. MEM (Var v) ops ==> v IN FDOM st /\ FLOOKUP st v <> SOME CL_Top) ==>
           const_eval_ops st ops <> EvalTop
Proof
  Induct_on `ops`
  \\ simp[const_eval_ops_def]
  \\ rpt gen_tac \\ strip_tac
  \\ `const_eval_operand st h <> CL_Top` by
       (irule const_eval_operand_not_top \\ rpt strip_tac \\ gvs[])
  \\ Cases_on `const_eval_operand st h` \\ gvs[]
  \\ `const_eval_ops st ops <> EvalTop` by
       (first_x_assum irule \\ rpt strip_tac \\ gvs[])
  \\ Cases_on `const_eval_ops st ops` \\ gvs[]
QED

(* Helper: const_try_fold never returns CL_Top when all Var operands are
   in FDOM with non-CL_Top values *)
Triviality const_try_fold_not_top[local]:
  !op st ops. (!v. MEM (Var v) ops ==> v IN FDOM st /\ FLOOKUP st v <> SOME CL_Top) ==>
              const_try_fold op st ops <> CL_Top
Proof
  simp[const_try_fold_def]
  \\ rpt gen_tac \\ strip_tac
  \\ `const_eval_ops st ops <> EvalTop` by
       (irule const_eval_ops_not_top \\ simp[])
  \\ Cases_on `const_eval_ops st ops` \\ gvs[]
  \\ BasicProvers.EVERY_CASE_TAC
QED

(* Single output case: the core of sccp_transfer_output_not_top *)
Triviality sccp_transfer_single_output_not_top[local]:
  !fn inst lat out.
    lat.sl_executable /\
    ~is_terminator inst.inst_opcode /\
    inst.inst_opcode <> PHI /\
    inst.inst_outputs = [out] /\
    (!v. MEM (Var v) inst.inst_operands ==>
         v IN FDOM lat.sl_vals /\ FLOOKUP lat.sl_vals v <> SOME CL_Top) ==>
    FLOOKUP (sccp_transfer_inst fn inst lat).sl_vals out <> SOME CL_Top
Proof
  rpt gen_tac \\ strip_tac
  \\ simp[sccp_transfer_inst_def, FLOOKUP_UPDATE]
  \\ Cases_on `inst.inst_opcode = ASSIGN`
  \\ simp[]
  \\ BasicProvers.EVERY_CASE_TAC
  \\ simp[FLOOKUP_UPDATE]
  \\ TRY (irule const_eval_operand_not_top
          \\ rpt strip_tac \\ gvs[] \\ NO_TAC)
  \\ irule const_try_fold_not_top \\ simp[]
QED

Triviality sccp_transfer_output_not_top[local]:
  !fn inst lat x.
    lat.sl_executable /\ inst.inst_opcode <> PHI /\
    ~is_terminator inst.inst_opcode /\
    MEM x inst.inst_outputs /\
    (!v. MEM (Var v) inst.inst_operands ==>
         v IN FDOM lat.sl_vals /\ FLOOKUP lat.sl_vals v <> SOME CL_Top) ==>
    FLOOKUP (sccp_transfer_inst fn inst lat).sl_vals x <> SOME CL_Top
Proof
  rpt gen_tac >> strip_tac >> Cases_on `inst.inst_outputs` \\ gvs[]
  \\ Cases_on `t`
  \\ gvs[]
  >- metis_tac[sccp_transfer_single_output_not_top]
  \\ simp[sccp_transfer_inst_def]
  \\ BasicProvers.EVERY_CASE_TAC \\ simp[]
  \\ irule foldl_bottom_not_top \\ simp[FLOOKUP_UPDATE]
QED

(* Successful terminators contribute their concrete successor to the target map. *)
val term_succ_base_tac =
  fs[sccp_transfer_inst_def, step_inst_base_def, AllCaseEqs()] >>
  gvs[jump_to_def, is_terminator_def, FDOM_FUPDATE_LIST];

Theorem sccp_transfer_term_succ_in_targets:
  !inst fn lat s s'.
    inst_wf inst /\ is_terminator inst.inst_opcode /\
    cond_const_sound lat.sl_vals s /\ lat.sl_executable /\
    (!sel rest dst.
       inst.inst_opcode = DJMP /\ inst.inst_operands = sel::rest /\
       const_eval_operand lat.sl_vals sel = CL_Label dst ==>
       eval_operand sel s = FLOOKUP s.vs_labels dst) /\
    step_inst_base inst s = OK s' ==>
    s'.vs_current_bb IN FDOM (sccp_transfer_inst fn inst lat).sl_targets
Proof
  rpt strip_tac >>
  Cases_on `inst.inst_opcode` >> fs[is_terminator_def]
  >- term_succ_base_tac
  >- (fs[step_inst_base_def, AllCaseEqs()] >>
      gvs[jump_to_def] >>
      rename1 `inst.inst_operands = [test_op; Label taken; Label other]` >>
      `!c. const_eval_operand lat.sl_vals test_op = CL_Const c ==>
        eval_operand test_op s = SOME c` by
        (rpt strip_tac >> irule cond_const_eval_operand_sound >> simp[] >>
         metis_tac[optionTheory.NOT_NONE_SOME]) >>
      simp[sccp_transfer_inst_def, is_terminator_def, FDOM_FUPDATE_LIST] >>
      Cases_on `const_eval_operand lat.sl_vals test_op` >> fs[] >>
      res_tac >> gvs[])
  >- (fs[step_inst_base_def, AllCaseEqs()] >>
      gvs[jump_to_def] >>
      rename1 `inst.inst_operands = sel::label_ops` >>
      rename1 `extract_labels label_ops = SOME labels` >>
      `EVERY (\op. IS_SOME (get_label op)) label_ops` by
        (drule extract_labels_all_labels >> simp[]) >>
      `FILTER IS_SOME (MAP get_label label_ops) = MAP get_label label_ops` by
        simp[FILTER_EQ_ID, EVERY_MAP, combinTheory.o_DEF] >>
      `MAP THE (FILTER IS_SOME (MAP get_label label_ops)) = labels` by
        (simp[] >> rewrite_tac[MAP_MAP_o] >> drule_all extract_labels_eq_map >> simp[]) >>
      simp[sccp_transfer_inst_def, is_terminator_def, FDOM_FUPDATE_LIST] >>
      Cases_on `const_eval_operand lat.sl_vals sel` >> fs[] >>
      fs[MAP_MAP_o, combinTheory.o_DEF] >>
      imp_res_tac resolve_label_addr_some_unique >> metis_tac[])
  >- term_succ_base_tac
  >- term_succ_base_tac
  >- term_succ_base_tac
  >- term_succ_base_tac
  >- term_succ_base_tac
  >- (term_succ_base_tac >> pairarg_tac >> gvs[])
  >- term_succ_base_tac
  >- term_succ_base_tac
  >- term_succ_base_tac
QED

(* ===== Intra-block FDOM+non-CL_Top invariant preservation ===== *)

(* Per-step: if FDOM s.vs_vars is covered by lat with non-CL_Top,
   and step_inst succeeds, then FDOM s'.vs_vars is covered by
   (sccp_transfer_inst fn inst lat) with non-CL_Top.
   This is transfer_sound for the coverage predicate. *)
(* For non-PHI, non-terminator, non-ASSIGN, non-foldable opcodes,
   outputs get CL_Bottom in the transfer *)
Triviality foldl_fupdate_bottom_mem[local]:
  !outs l x. MEM x outs ==>
    FLOOKUP (FOLDL (\m v. m |+ (v, CL_Bottom)) l outs) x = SOME CL_Bottom
Proof
  Induct >> simp[FLOOKUP_UPDATE] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  (* x = h case: either MEM h outs (IH) or not (FLOOKUP_UPDATE) *)
  Cases_on `MEM h outs`
  >- metis_tac[]
  >> imp_res_tac (cj 2 foldl_fupdate_bottom) >> gvs[FLOOKUP_UPDATE]
QED

(* Key insight: FOLDL CL_Bottom preserves existing CL_Bottom entries *)
Triviality foldl_fupdate_bottom_preserves[local]:
  !outs l x. FLOOKUP l x = SOME CL_Bottom ==>
    FLOOKUP (FOLDL (\m v. m |+ (v, CL_Bottom)) l outs) x = SOME CL_Bottom
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[FLOOKUP_UPDATE]
QED

Triviality sccp_transfer_nonfoldable_bottom[local]:
  !fn inst lat x.
    lat.sl_executable /\
    ~is_terminator inst.inst_opcode /\
    inst.inst_opcode <> PHI /\ inst.inst_opcode <> ASSIGN /\
    ~is_sccp_foldable inst.inst_opcode /\
    MEM x inst.inst_outputs ==>
    FLOOKUP (sccp_transfer_inst fn inst lat).sl_vals x = SOME CL_Bottom
Proof
  rpt strip_tac >>
  simp[sccp_transfer_inst_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  TRY (simp[FLOOKUP_UPDATE] >> NO_TAC) >>
  TRY (irule foldl_fupdate_bottom_mem >> simp[] >> NO_TAC) >>
  irule foldl_fupdate_bottom_preserves >> simp[FLOOKUP_UPDATE]
QED

(* If lookup_var is preserved from s to s' and x ∈ FDOM s', then
   x ∈ FDOM s *)
Theorem lookup_var_fdom_back:
  lookup_var x s' = lookup_var x s /\ x IN FDOM s'.vs_vars ==>
  x IN FDOM s.vs_vars
Proof
  gvs[lookup_var_def] >>
  Cases_on `FLOOKUP s'.vs_vars x` >> Cases_on `FLOOKUP s.vs_vars x` >>
  gvs[flookup_thm]
QED

(* Case 1: Terminator — sl_vals unchanged, vars unchanged *)
Triviality sccp_fdom_terminator[local]:
  !fn inst lat s s'' fuel run_ctx x.
    is_terminator inst.inst_opcode /\
    step_inst fuel run_ctx inst s = OK s'' /\
    x IN FDOM s''.vs_vars /\
    (!x. x IN FDOM s.vs_vars ==>
       x IN FDOM lat.sl_vals /\ FLOOKUP lat.sl_vals x <> SOME CL_Top) ==>
    x IN FDOM (sccp_transfer_inst fn inst lat).sl_vals /\
    FLOOKUP (sccp_transfer_inst fn inst lat).sl_vals x <> SOME CL_Top
Proof
  rpt gen_tac >> strip_tac >>
  imp_res_tac sccp_transfer_terminator_vals >>
  imp_res_tac step_terminator_preserves_vars >>
  `x IN FDOM s.vs_vars` by metis_tac[lookup_var_fdom_back] >>
  gvs[]
QED

(* Bridge: step_inst OK + invariant + foldable/ASSIGN => operand coverage.
   Combines step_inst_nonerr_var_fdom with the FDOM/¬Top invariant.
   Only needed for foldable/ASSIGN opcodes (nonfoldable get CL_Bottom anyway). *)
Triviality sccp_operand_coverage[local]:
  !inst lat s s'' fuel run_ctx.
    (is_sccp_foldable inst.inst_opcode \/ inst.inst_opcode = ASSIGN) /\
    inst_wf inst /\
    step_inst fuel run_ctx inst s = OK s'' /\
    (!x. x IN FDOM s.vs_vars ==>
       x IN FDOM lat.sl_vals /\ FLOOKUP lat.sl_vals x <> SOME CL_Top) ==>
    (!v. MEM (Var v) inst.inst_operands ==>
       v IN FDOM lat.sl_vals /\ FLOOKUP lat.sl_vals v <> SOME CL_Top)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac
  \\ first_x_assum irule
  \\ irule step_inst_nonerr_var_fdom
  \\ qexistsl_tac [`run_ctx`, `fuel`, `inst`] >> gvs[MEM]
  \\ Cases_on `inst.inst_opcode` >> gvs[is_sccp_foldable_def]
QED

(* Case 2b: Non-PHI, foldable/ASSIGN output *)
Triviality sccp_fdom_output_foldable[local]:
  !fn inst lat s s'' fuel run_ctx x.
    lat.sl_executable /\
    ~is_terminator inst.inst_opcode /\
    inst.inst_opcode <> PHI /\
    (is_sccp_foldable inst.inst_opcode \/ inst.inst_opcode = ASSIGN) /\
    MEM x inst.inst_outputs /\
    inst_wf inst /\
    step_inst fuel run_ctx inst s = OK s'' /\
    (!x. x IN FDOM s.vs_vars ==>
       x IN FDOM lat.sl_vals /\ FLOOKUP lat.sl_vals x <> SOME CL_Top) ==>
    FLOOKUP (sccp_transfer_inst fn inst lat).sl_vals x <> SOME CL_Top
Proof
  rpt gen_tac >> strip_tac >>
  irule sccp_transfer_output_not_top >> simp[] >>
  mp_tac (Q.SPECL [`inst`, `lat`, `s`, `s''`, `fuel`, `run_ctx`]
    sccp_operand_coverage) >> simp[]
QED

(* Case 2c: Non-PHI, nonfoldable output *)
Triviality sccp_fdom_output_nonfoldable[local]:
  !fn inst lat x.
    lat.sl_executable /\
    ~is_terminator inst.inst_opcode /\
    inst.inst_opcode <> PHI /\
    ~is_sccp_foldable inst.inst_opcode /\ inst.inst_opcode <> ASSIGN /\
    MEM x inst.inst_outputs ==>
    FLOOKUP (sccp_transfer_inst fn inst lat).sl_vals x <> SOME CL_Top
Proof
  rpt gen_tac >> strip_tac
  \\ imp_res_tac sccp_transfer_nonfoldable_bottom >> gvs[]
QED

(* Case 2: Non-terminator, x is an output — combine subcases *)
Triviality sccp_fdom_output[local]:
  !fn inst lat s s'' fuel run_ctx x.
    lat.sl_executable /\
    ~is_terminator inst.inst_opcode /\
    MEM x inst.inst_outputs /\
    inst_wf inst /\
    step_inst fuel run_ctx inst s = OK s'' /\
    (!x. x IN FDOM s.vs_vars ==>
       x IN FDOM lat.sl_vals /\ FLOOKUP lat.sl_vals x <> SOME CL_Top) ==>
    x IN FDOM (sccp_transfer_inst fn inst lat).sl_vals /\
    FLOOKUP (sccp_transfer_inst fn inst lat).sl_vals x <> SOME CL_Top
Proof
  rpt gen_tac >> strip_tac >>
  drule step_inst_ok_imp_not_phi >> strip_tac >>
  conj_tac >- (irule sccp_transfer_outputs_in_fdom >> simp[]) >>
  Cases_on `is_sccp_foldable inst.inst_opcode \/ inst.inst_opcode = ASSIGN`
  >- (drule_all sccp_fdom_output_foldable >> simp[]) >>
  irule sccp_fdom_output_nonfoldable >> fs[]
QED

(* Case 3: Non-terminator, x is not an output.
   Key insight: sccp_transfer_non_output_flookup preserves FLOOKUP for non-outputs,
   so FDOM and ¬Top transfer directly from the invariant. *)
Triviality sccp_fdom_non_output[local]:
  !fn inst lat s s'' fuel run_ctx x.
    ~is_terminator inst.inst_opcode /\
    ~MEM x inst.inst_outputs /\
    step_inst fuel run_ctx inst s = OK s'' /\
    x IN FDOM s''.vs_vars /\
    (!x. x IN FDOM s.vs_vars ==>
       x IN FDOM lat.sl_vals /\ FLOOKUP lat.sl_vals x <> SOME CL_Top) ==>
    x IN FDOM (sccp_transfer_inst fn inst lat).sl_vals /\
    FLOOKUP (sccp_transfer_inst fn inst lat).sl_vals x <> SOME CL_Top
Proof
  rpt gen_tac >> strip_tac
  \\ `lookup_var x s'' = lookup_var x s` by
    metis_tac[step_preserves_non_output_vars]
  \\ `x IN FDOM s.vs_vars` by metis_tac[lookup_var_fdom_back]
  \\ imp_res_tac sccp_transfer_non_output_flookup
  \\ res_tac >> gvs[] >> metis_tac[flookup_thm]
QED

(* sccp_transfer_inst preserves the FDOM/non-CL_Top coverage invariant
   through each step *)
Theorem sccp_transfer_sound_fdom:
  !fn. transfer_sound_wf
    (\lat s. lat.sl_executable ==> !x. x IN FDOM s.vs_vars ==>
       x IN FDOM lat.sl_vals /\ FLOOKUP lat.sl_vals x <> SOME CL_Top)
    sccp_transfer_inst fn
Proof
  REWRITE_TAC[transfer_sound_wf_def] >> BETA_TAC >>
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >> strip_tac >>
  rename1 `step_inst fuel run_ctx inst s = OK s_next` >>
  rename1 `(sccp_transfer_inst fn inst lat).sl_executable` >>
  `lat.sl_executable` by (Cases_on `lat.sl_executable` >> fs[sccp_transfer_inst_def]) >>
  fs[] >> Cases_on `is_terminator inst.inst_opcode`
  >- (drule_all sccp_fdom_terminator >> simp[]) >>
  Cases_on `MEM x inst.inst_outputs`
  >- (drule_all sccp_fdom_output >> simp[]) >>
  drule_all sccp_fdom_non_output >> simp[]
QED

(* ===== PHI evaluation on incoming edges ===== *)

Theorem sccp_eval_phis_cons:
  !h t src_lbl src_vals lat.
    sccp_eval_phis_for_edge src_lbl src_vals (h::t) lat =
    sccp_eval_phis_for_edge src_lbl src_vals t
      (if h.inst_opcode = PHI then
         case sccp_eval_phi_for_edge src_lbl src_vals h of
           NONE => lat
         | SOME (out, v) => lat with sl_vals := lat.sl_vals |+ (out, v)
       else lat)
Proof
  simp[sccp_eval_phis_for_edge_def]
QED

Theorem sccp_eval_phis_preserves_non_phi:
  !instrs src_lbl src_vals lat x.
    (!inst. MEM inst instrs /\ inst.inst_opcode = PHI ==>
       ~MEM x inst.inst_outputs) ==>
    FLOOKUP (sccp_eval_phis_for_edge src_lbl src_vals instrs lat).sl_vals x =
    FLOOKUP lat.sl_vals x
Proof
  Induct THEN1 simp[sccp_eval_phis_for_edge_def]
  \\
  rpt gen_tac >> strip_tac
  \\
  (* simp uses IH to reduce sccp_eval_phis_for_edge (h::instrs) to
     one-step update. After this, goal is about single-step effect. *)
  simp[Once sccp_eval_phis_cons]
  \\
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `sccp_eval_phi_for_edge src_lbl src_vals h` >> simp[] >>
  PairCases_on `x'` >> simp[FLOOKUP_UPDATE] >>
  imp_res_tac sccp_eval_phi_output_bound >>
  `~MEM x h.inst_outputs` by (first_x_assum (qspec_then `h` mp_tac) >> simp[]) >>
  `x'0 <> x` by (CCONTR_TAC >> gvs[]) >>
  simp[]
QED

(* The function entry label is in cfg_dfs_pre *)
Theorem entry_label_in_dfs_pre:
  !fn lbl. fn_entry_label fn = SOME lbl ==>
    MEM lbl (cfg_analyze fn).cfg_dfs_pre
Proof
  rpt strip_tac >> fs[fn_entry_label_def] >>
  Cases_on `entry_block fn` >> gvs[] >>
  imp_res_tac cfg_analyze_preorder_entry_first >>
  Cases_on `(cfg_analyze fn).cfg_dfs_pre` >> gvs[]
QED

(* ===== Function-level lift_result ===== *)

Theorem sccp_bt_length:
  !bb bottom result.
    LENGTH (analysis_block_transform bottom result
      (\lat inst. [if lat.sl_executable then sccp_inst lat.sl_vals inst else inst])
      bb).bb_instructions = LENGTH bb.bb_instructions
Proof
  simp[analysis_block_transform_def, flat_mapi_singleton, indexedListsTheory.LENGTH_MAPi]
QED

Theorem sccp_bt_el:
  !bb bottom result idx.
    idx < LENGTH bb.bb_instructions ==>
    EL idx (analysis_block_transform bottom result
      (\lat inst. [if lat.sl_executable then sccp_inst lat.sl_vals inst else inst])
      bb).bb_instructions =
    if (df_at bottom result bb.bb_label idx).sl_executable then
      sccp_inst (df_at bottom result bb.bb_label idx).sl_vals (EL idx bb.bb_instructions)
    else EL idx bb.bb_instructions
Proof
  simp[analysis_block_transform_def, flat_mapi_singleton, indexedListsTheory.EL_MAPi]
QED

(* sccp_inst is the identity on PHI instructions *)
Theorem sccp_inst_phi_identity:
  !st inst. inst.inst_opcode = PHI ==> sccp_inst st inst = inst
Proof
  simp[sccp_inst_def]
QED

(* PHIs are handled on incoming edges. The sequential transfer leaves them alone. *)
Theorem sccp_transfer_phi_identity:
  !f inst lat.
    inst.inst_opcode = PHI ==>
    sccp_transfer_inst f inst lat = lat
Proof
  simp[sccp_transfer_inst_def]
QED
