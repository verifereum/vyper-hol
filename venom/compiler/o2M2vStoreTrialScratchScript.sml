(* Scratch: Mem2Var store-line trial statements (repaired form). Statements only. *)
Theory o2M2vStoreTrialScratch
Ancestors
  relation sccpDefs cfgDefs dfAnalyzeDefs venomWf o2M2vStoreLineScratch
  o2M2vStoreLoweringAssemblyScratch
  o2M2vAoWalkEndpointsScratch
  o2M2vReadonlyReachScratch
  context algebraicOptDefs affineFoldingDefs o2UnitShapeDefs
  venomFnScheduleRunner irSupply simplifyCfgDefs assignElimDefs mem2varDefs
  dfgDefs unitShapeDefs o1PassContract simplifyCfgReachuses
  venomWeakSsaDefs assignElimPassProofs venomPipelineRunner venomPassSchedule
  o2PtrRow paramLayout memLocDefs ptrDiscipline readonlyMemoryArgsDefs
  invokeCopyFwdCommonDefs compileUnit vyperCompiler vyperTypeContract
  functionInlinerDefs functionInlinerContract o2FunctionInlinerContract
  functionInlinerSiteInv functionInlinerPtrCheck fcgDefs o2PtrRowBase
  callLayoutDefs venomExecSemantics unitShapeDefs
  finite_map rich_list list sccpProofsBase venomInst venomState
  simplifyCfgMergeStatic simplifyCfgStruct simplifyCfgPhiProps
  simplifyCfgWfssa simplifyCfgBypassDataflow simplifyCfgInvariant
  simplifyCfgPhiRepair simplifyCfgSsaform cfgWf makeSsaCurrentCfg
  simplifyCfgChainDataflow cfgTransform cfgTransformProps venomExecProps
  venomExecProofs venomFnInstsProofs sorting simplifyCfgDataflow venomWfProps
  functionInlinerWf functionInlinerSiteLayout functionInlinerPhiTransport
  o2M2vInlineWriterCountScratch o2M2vInlineRetainedMemberScratch
  o2M2vInlineCloneEmissionScratch o2M2vInlineCloneMemberScratch
  o2M2vInlineWitnessLayoutScratch o2M2vInlineWitnessPositionsScratch
  o2M2vInlineOnPathAddScratch o2M2vInlineForcedAddScratch
  o2M2vStoreWriteHelpersScratch assignElimStructure assignElimMap passSharedDefs
  dfgAnalysisProps sccpConvergence dfAnalyzeProofs sccpCorrectnessProofs sccpSound
  o2ScfgDjumpSelectorTransport stackPlanTypes worklistDefs worklistWfProofs
  cfgHelpers cfgAnalysisProps o2ScfgDjumpSccp o2ScfgDjumpSccpShape simplifyCfgLabelProps
  o2PassContract o2WalkInputInvariant functionInlinerScopedGuard
  affineFoldingProofs affineFoldingBoundary ssaAvailablePred venomSsaAvailability
  typedCopyLoopLayoutPtr typedCopyArrayPtr aggregateTypedCopyRawShape entryInternalAppend

(* SCCP 5->6 carry, first obligation: a block SCCP marks executable has a
   contributing initialization edge.  Over landed SCCP definitions only
   (main 09e0b636f7): sccp_df_analyze, sccp_edge_transfer, sccp_bottom,
   const_meet, const_lookup (sccpDefs); df_at, df_boundary (dfAnalyzeDefs);
   cfg_preds_of, cfg_analyze (cfgDefs).  No new definition.

   E p l (the RTC relation in (a), the premise of (b)): p is a CFG predecessor of l whose exit value is executable and has
   l among its executable targets, so sccp_edge_transfer fn p l is not
   sccp_bottom and enters the join that sccp_joined takes at l.

   (a) Initialization: an executable block is reached from the entry through
       E edges.  The worklist reaches the least fixpoint from sccp_bottom, so
       no executable cycle justifies itself; the fixpoint equation (meet
       closure, sccp_boundary_fixpoint / sccp_inter_fwd) does not exclude
       one and does not give (a).  For a loop header, the last E edge of a
       shortest such chain is its initialization edge.
   (b) Contribution: for every E edge into the block, the block's entry
       value lies below the edge's transferred value in the constant
       lattice (const_meet J e = J, pointwise through const_lookup). *)

(* Q1: which way the const_meet order runs, and why the analysis value of
   v's JNZ condition cannot sit above the constant branch_forces computes.

   Order: a below b  <=>  const_meet a b = a   (sccpDefs:33-41).
   CL_Top is the top (meet identity), CL_Bottom the overdefined element and
   the least; sccp_bottom's values are all CL_Top (FEMPTY under
   const_lookup), so the branch_forces run starts at the top.

   The 5->6 sketch's inequality is  analysis below run  at every point of
   u and v (monotonicity from the top start, deliverable 1 (b) at the edge).
   At v's JNZ the run holds CL_Const c, so the analysis holds CL_Const c or
   CL_Bottom: the third order fact.  An element strictly above CL_Const c is
   CL_Top only, and it is excluded by the same inequality (fourth fact).
   No per-instruction argument about where the condition is defined is
   needed: only the transfer definitions' monotonicity.

   And the carry needs less than "not both targets": CL_Bottom does give
   both targets, and sccp_inst then keeps the JNZ (sccpDefs:327-336), so w
   stays a successor.  What would break the carry is a CL_Const selecting
   the other label, or a CL_Label; neither is below CL_Const c. *)

Theorem const_meet_top_identity:
  !x. const_meet CL_Top x = x /\ const_meet x CL_Top = x
Proof
  Cases >> simp[const_meet_def]
QED

Theorem const_meet_bottom_least:
  !x. const_meet CL_Bottom x = CL_Bottom
Proof
  Cases >> simp[const_meet_def]
QED

Theorem const_below_const:
  !a c. const_meet a (CL_Const c) = a <=> a = CL_Const c \/ a = CL_Bottom
Proof
  Cases >> simp[const_meet_def] >> rw[]
QED

Theorem const_top_not_below_const:
  !c. const_meet CL_Top (CL_Const c) <> CL_Top
Proof
  simp[const_meet_def]
QED

Theorem sccp_bottom_vals_top:
  !x. const_lookup sccp_bottom.sl_vals x = CL_Top
Proof
  simp[sccp_bottom_def, const_lookup_def]
QED

(* ===================================================================== *)
(* Deliverable 5: the trial statements, in the road session's order.     *)
(* Every theorem text is suspended (cheat): nothing here is proved.       *)
(* ===================================================================== *)

(* ----- 1. Monotonicity, the exact form the 5->6 sketch uses ----------- *)

(* a below b (const_meet order) on values; executability equal.  Targets
   are not compared: the sketch reads targets only at v's JNZ, through
   const_below_const and sccp_inst's JNZ case. *)
Theorem trial_const_meet_refl[local]:
  const_meet a a = a
Proof
  Cases_on `a` >> simp[const_meet_def]
QED

Theorem trial_const_operand_mono[local]:
  (!x. const_meet (const_lookup a x) (const_lookup b x) = const_lookup a x) ==>
  const_meet (const_eval_operand a op) (const_eval_operand b op) =
    const_eval_operand a op
Proof
  Cases_on `op` >> simp[const_eval_operand_def, const_meet_def]
QED

Theorem trial_const_eval_ops_mono[local]:
  !ops a b.
    (!x. const_meet (const_lookup a x) (const_lookup b x) = const_lookup a x) ==>
    const_eval_ops a ops = EvalBottom \/
    const_eval_ops b ops = EvalTop \/
    const_eval_ops a ops = const_eval_ops b ops
Proof
  Induct >> simp[const_eval_ops_def] >> rpt gen_tac >> strip_tac >>
  rename1 `const_eval_operand a op` >>
  `const_meet (const_eval_operand a op) (const_eval_operand b op) =
    const_eval_operand a op` by metis_tac[trial_const_operand_mono] >>
  last_x_assum (qspecl_then [`a`,`b`] mp_tac) >> simp[] >>
  Cases_on `const_eval_operand b op` >>
  Cases_on `const_eval_operand a op` >> gvs[const_meet_def] >>
  Cases_on `const_eval_ops b ops` >> Cases_on `const_eval_ops a ops` >>
  gvs[] >> qpat_x_assum `(if _ then _ else _) = _` mp_tac >> rw[]
QED

Theorem trial_const_try_fold_mono[local]:
  (!x. const_meet (const_lookup a x) (const_lookup b x) = const_lookup a x) ==>
  const_meet (const_try_fold opc a ops) (const_try_fold opc b ops) =
    const_try_fold opc a ops
Proof
  strip_tac >> drule_then (qspec_then `ops` mp_tac) trial_const_eval_ops_mono >>
  simp[const_try_fold_def] >>
  Cases_on `const_eval_ops a ops` >> Cases_on `const_eval_ops b ops` >>
  gvs[const_meet_def, const_meet_bottom_least, const_meet_top_identity,
      trial_const_meet_refl] >> CASE_TAC >> simp[const_meet_def]
QED

Theorem trial_const_update_mono[local]:
  (!x. const_meet (const_lookup a x) (const_lookup b x) = const_lookup a x) /\
  const_meet v w = v ==>
  !x. const_meet (const_lookup (a |+ (out,v)) x)
                 (const_lookup (b |+ (out,w)) x) =
      const_lookup (a |+ (out,v)) x
Proof
  strip_tac >> gen_tac >> Cases_on `x = out` >>
  gvs[const_lookup_def, FLOOKUP_UPDATE]
QED

Theorem trial_const_forget_mono[local]:
  !outs a b.
    (!x. const_meet (const_lookup a x) (const_lookup b x) = const_lookup a x) ==>
    !x. const_meet
       (const_lookup (FOLDL (\l v. l |+ (v,CL_Bottom)) a outs) x)
       (const_lookup (FOLDL (\l v. l |+ (v,CL_Bottom)) b outs) x) =
       const_lookup (FOLDL (\l v. l |+ (v,CL_Bottom)) a outs) x
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >> irule trial_const_update_mono >>
  simp[const_meet_def]
QED

Theorem sccp_transfer_inst_vals_mono:
  !fn inst a b.
    a.sl_executable = b.sl_executable /\
    (!x. const_meet (const_lookup a.sl_vals x) (const_lookup b.sl_vals x) =
         const_lookup a.sl_vals x) ==>
    (sccp_transfer_inst fn inst a).sl_executable =
    (sccp_transfer_inst fn inst b).sl_executable /\
    !x. const_meet (const_lookup (sccp_transfer_inst fn inst a).sl_vals x)
                   (const_lookup (sccp_transfer_inst fn inst b).sl_vals x) =
        const_lookup (sccp_transfer_inst fn inst a).sl_vals x
Proof
  rpt gen_tac >> strip_tac >> simp[sccp_transfer_executable] >>
  Cases_on `a.sl_executable` >> Cases_on `inst.inst_opcode = PHI` >>
  gvs[sccp_transfer_inst_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `inst.inst_outputs` >> simp[] >>
  Cases_on `inst.inst_opcode = ASSIGN` >> simp[] >>
  BasicProvers.EVERY_CASE_TAC >> simp[] >>
  metis_tac[trial_const_update_mono, trial_const_forget_mono,
            trial_const_operand_mono, trial_const_try_fold_mono,
            const_meet_def]
QED

(* Both sides have the edge's target among their targets (u ends in
   JMP [Label v] on both). *)
Theorem trial_sccp_phi_fold_mono[local]:
  !instrs src va vb a b.
    a.sl_executable = b.sl_executable /\
    (!x. const_meet (const_lookup va x) (const_lookup vb x) = const_lookup va x) /\
    (!x. const_meet (const_lookup a.sl_vals x) (const_lookup b.sl_vals x) =
         const_lookup a.sl_vals x) ==>
    (sccp_eval_phis_for_edge src va instrs a).sl_executable =
    (sccp_eval_phis_for_edge src vb instrs b).sl_executable /\
    !x. const_meet
      (const_lookup (sccp_eval_phis_for_edge src va instrs a).sl_vals x)
      (const_lookup (sccp_eval_phis_for_edge src vb instrs b).sl_vals x) =
      const_lookup (sccp_eval_phis_for_edge src va instrs a).sl_vals x
Proof
  Induct >> simp[sccp_eval_phis_for_edge_def] >> rpt gen_tac >> strip_tac >>
  PURE_REWRITE_TAC[GSYM sccp_eval_phis_for_edge_def] >>
  first_x_assum irule >> simp[] >>
  rename1 `inst.inst_opcode = PHI` >>
  Cases_on `inst.inst_opcode = PHI` >> simp[sccp_eval_phi_for_edge_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  metis_tac[trial_const_update_mono, trial_const_operand_mono]
QED

Theorem sccp_edge_transfer_vals_mono:
  !fn u v a b.
    a.sl_executable = b.sl_executable /\
    FLOOKUP a.sl_targets v <> NONE /\ FLOOKUP b.sl_targets v <> NONE /\
    (!x. const_meet (const_lookup a.sl_vals x) (const_lookup b.sl_vals x) =
         const_lookup a.sl_vals x) ==>
    (sccp_edge_transfer fn u v a).sl_executable =
    (sccp_edge_transfer fn u v b).sl_executable /\
    !x. const_meet (const_lookup (sccp_edge_transfer fn u v a).sl_vals x)
                   (const_lookup (sccp_edge_transfer fn u v b).sl_vals x) =
        const_lookup (sccp_edge_transfer fn u v a).sl_vals x
Proof
  rpt gen_tac >> strip_tac >> simp[sccp_edge_transfer_def] >>
  irule trial_sccp_phi_fold_mono >> simp[]
QED

(* ----- 2. SCCP 5 -> 6 carry ------------------------------------------- *)

(* Same text as the frozen carry (carries :5700), over the amended line.

   Disjunct case, lemma by lemma (L = landed, O = owed):
    1. O  sccp_transfer_inst_vals_mono, sccp_edge_transfer_vals_mono (above),
          and their FOLDL lift (local, by induction on the list).
    2. L  m2v_sccp_site_transport (carries :2460): output blocks are
          sccp_transform_block images, entry kept, an output path is an
          input path.  So the row-5 line applies to the row-6 path.
    3. O  output entry paths stay executable: for every entry path of the
          output, each block's df_at ... 0 is executable and each
          consecutive pair p -> l has l in p's df_boundary targets.  By
          induction along the path from the entry, using
          L sccp_transfer_term_succ_in_targets (sccpProofsBase:771),
          L sccp_inter_fwd / sccp_intra_fwd (sccpProofsBase:169-200),
          L sccp_boundary_fixpoint (sccpProofsBase:201) with
          L const_lookup_sccp_join (sccpConvergence:652): the boundary is
          below the exit value, and the output terminator is sccp_inst's
          image of the input one (sccpDefs:321-343).
    4. O  sccp_executable_has_contributing_edge, half (b) only
          (deliverable 1).  Half (a) is NOT used: the obligated row-6 path
          starts at the entry, so 3 walks it and every block on it comes with
          its predecessor on the path as an executable contributing edge.
          The chain from the entry is the path itself.  (a) would only be
          needed for an executable block given without a path.
    5. O  analysis below run at every index of u and v: start at the top
          (sccp_bottom_vals_top), 1 through u (df_at u 0 executable by 3),
          4 at the edge u -> v, 1 through v up to the JNZ.  For u = v, start
          at v from the top, without 4.
    6. O  const_below_const (q1_order): at the JNZ the analysis holds
          CL_Const c or CL_Bottom.
    7. L  sccp_inst on the JNZ (sccpDefs:327-336): CL_Const c gives
          JMP [Label w]; otherwise the JNZ stays.  Either way w is in v's
          successors in the output, so fn_cfg_edge g v w.
    8. L  fn_reachable (venomWf:581): the path's prefix to v plus the edge
          v -> w.  If w was on the path, the prefix alone.
    9. L  m2v_sccp_write_vars_not_const (carries :2433): the W operand
          stays a Var, so the output block holds an ADD with an operand in W.
          The other operand may become a literal (the rows 6-8 form allows
          it).
   10. L  W at row 6 from W at row 5: m2v_sccp_write_forward (carries :2611).
   The write case and the guard stay as in the frozen carry
   (m2v_sccp_guard_back :2656, m2v_sccp_writer_site :2630, plus the INVOKE
   sibling of the 19 Dec table). *)
Theorem sccp_transfer_fold_vals_mono:
  !instrs fn a b.
    a.sl_executable = b.sl_executable /\
    (!x. const_meet (const_lookup a.sl_vals x) (const_lookup b.sl_vals x) =
         const_lookup a.sl_vals x) ==>
    (FOLDL (\lat i. sccp_transfer_inst fn i lat) a instrs).sl_executable =
    (FOLDL (\lat i. sccp_transfer_inst fn i lat) b instrs).sl_executable /\
    !x. const_meet
      (const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a instrs).sl_vals x)
      (const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) b instrs).sl_vals x) =
      const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a instrs).sl_vals x
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >> metis_tac[sccp_transfer_inst_vals_mono]
QED

Theorem trial_const_meet_order[local]:
  const_meet a b = a <=> a = CL_Bottom \/ b = CL_Top \/ a = b
Proof
  Cases_on `a` >> Cases_on `b` >> simp[const_meet_def] >> rw[]
QED

Theorem trial_const_meet_trans[local]:
  const_meet a b = a /\ const_meet b c = b ==> const_meet a c = a
Proof
  rw[trial_const_meet_order] >> gvs[]
QED

Theorem trial_const_meet_below[local]:
  const_meet (const_meet a b) a = const_meet a b /\
  const_meet (const_meet a b) b = const_meet a b
Proof
  Cases_on `a` >> Cases_on `b` >> simp[const_meet_def] >> rw[const_meet_def]
QED

Theorem trial_join_fold_members[local]:
  !xs a v.
    const_meet (const_lookup (FOLDL sccp_join a xs).sl_vals v)
               (const_lookup a.sl_vals v) =
      const_lookup (FOLDL sccp_join a xs).sl_vals v /\
    !b. MEM b xs ==>
      const_meet (const_lookup (FOLDL sccp_join a xs).sl_vals v)
                 (const_lookup b.sl_vals v) =
        const_lookup (FOLDL sccp_join a xs).sl_vals v
Proof
  Induct >> simp[trial_const_meet_refl] >> rpt gen_tac >>
  rename1 `sccp_join a hd` >>
  first_x_assum (qspecl_then [`sccp_join a hd`,`v`] strip_assume_tac) >>
  simp[] >> rpt conj_tac
  >- (irule trial_const_meet_trans >> goal_assum drule >>
      simp[const_lookup_sccp_join, trial_const_meet_below])
  >> rpt strip_tac >> gvs[]
  >> irule trial_const_meet_trans >> goal_assum drule >>
     simp[const_lookup_sccp_join, trial_const_meet_below]
QED

Theorem sccp_entry_below_predecessor:
  !fn lbl p x.
    wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
    MEM p (cfg_preds_of (cfg_analyze fn) lbl) ==>
    const_meet
      (const_lookup (df_at sccp_bottom (sccp_df_analyze fn) lbl 0).sl_vals x)
      (const_lookup
        (sccp_edge_transfer fn p lbl
           (df_boundary sccp_bottom (sccp_df_analyze fn) p)).sl_vals x) =
    const_lookup (df_at sccp_bottom (sccp_df_analyze fn) lbl 0).sl_vals x
Proof
  rpt gen_tac >> strip_tac >>
  `MEM lbl (fn_labels fn)` by metis_tac[cfg_dfs_pre_subset_fn_labels] >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    metis_tac[lookup_block_exists, fn_labels_def] >>
  drule_all sccp_inter_fwd >> strip_tac >> simp[] >>
  qabbrev_tac `es = MAP (\nbr. sccp_edge_transfer fn nbr lbl
                        (df_boundary sccp_bottom (sccp_df_analyze fn) nbr))
                        (cfg_preds_of (cfg_analyze fn) lbl)` >>
  qabbrev_tac `edge = sccp_edge_transfer fn p lbl
                        (df_boundary sccp_bottom (sccp_df_analyze fn) p)` >>
  `MEM edge es` by (simp[Abbr `edge`, Abbr `es`, MEM_MAP] >> qexists `p` >> simp[]) >>
  `es <> []` by metis_tac[MEM] >>
  simp_tac std_ss [sccp_joined_def, LET_THM] >>
  qpat_assum `Abbrev (es = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  `(case es of [] => sccp_bottom | _ => FOLDL sccp_join sccp_bottom es) =
     FOLDL sccp_join sccp_bottom es` by (Cases_on `es` >> simp[]) >>
  `const_meet (const_lookup (FOLDL sccp_join sccp_bottom es).sl_vals x)
               (const_lookup edge.sl_vals x) =
      const_lookup (FOLDL sccp_join sccp_bottom es).sl_vals x` by
    metis_tac[trial_join_fold_members] >>
  Cases_on `fn_entry_label fn` >> simp[] >>
  IF_CASES_TAC >>
  simp[const_lookup_sccp_join, sccp_bottom_vals_top, const_meet_top_identity] >>
  fs[Abbr `es`, Abbr `edge`]
QED

Theorem m2v_sccp_transfer_no_labels[local]:
  inst_wf i /\ inst_shape_ok_at ShapeO2 i /\
  (!v lbl. const_lookup lat.sl_vals v <> CL_Label lbl) ==>
  !v lbl. const_lookup (sccp_transfer_inst fn i lat).sl_vals v <> CL_Label lbl
Proof
  strip_tac >> rpt gen_tac >>
  Cases_on `~lat.sl_executable \/ i.inst_opcode = PHI`
  >- simp[sccp_transfer_inst_def] >> fs[] >>
  Cases_on `is_terminator i.inst_opcode`
  >- simp[sccp_transfer_terminator_vals] >>
  Cases_on `MEM v i.inst_outputs`
  >- (strip_tac >>
      `FLOOKUP (sccp_transfer_inst fn i lat).sl_vals v = SOME (CL_Label lbl)` by
        gvs[const_lookup_def, AllCaseEqs()] >>
      drule_all sccp_transfer_label_output >> strip_tac >>
      `~is_label_operand op` by
        (qpat_x_assum `inst_shape_ok_at ShapeO2 i` mp_tac >>
         simp[inst_shape_ok_at_def] >> simp[o2_label_positions_ok_def] >>
         simp[label_positions_ok_def]) >>
      Cases_on `op` >> gvs[const_eval_operand_def, is_label_operand_def]) >>
  simp[const_lookup_def, sccp_transfer_non_output_flookup] >>
  fs[const_lookup_def]
QED

Theorem m2v_sccp_phi_no_label[local]:
  inst_wf i /\ i.inst_opcode = PHI /\
  (!v lbl. const_lookup vals v <> CL_Label lbl) /\
  sccp_eval_phi_for_edge src vals i = SOME (v,cv) ==>
  !lbl. cv <> CL_Label lbl
Proof
  simp[sccp_eval_phi_for_edge_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 `FIND _ _ = SOME (lbl,op)` >>
  `phi_well_formed i.inst_operands` by gvs[inst_wf_def] >>
  `MEM (lbl,op) (sccp_phi_pairs i.inst_operands)` by
    metis_tac[venomInstTheory.FIND_MEM] >>
  `?y. op = Var y` by
    (qpat_x_assum `MEM (lbl,op) (sccp_phi_pairs _)` mp_tac >>
     simp[sccp_phi_pairs_well_formed, MEM_MAP, pairTheory.EXISTS_PROD] >> metis_tac[]) >>
  gvs[const_eval_operand_def]
QED

Theorem m2v_sccp_phi_fold_no_labels[local]:
  !instrs a.
    EVERY inst_wf instrs /\
    (!v lbl. const_lookup vals v <> CL_Label lbl) /\
    (!v lbl. const_lookup a.sl_vals v <> CL_Label lbl) ==>
    !v lbl. const_lookup (sccp_eval_phis_for_edge src vals instrs a).sl_vals v <>
            CL_Label lbl
Proof
  Induct >- simp[sccp_eval_phis_for_edge_def] >>
  rpt gen_tac >> strip_tac >>
  simp[Once sccp_eval_phis_cons] >>
  reverse (Cases_on `h.inst_opcode = PHI`)
  >- (simp[] >> first_x_assum irule >> fs[]) >>
  Cases_on `sccp_eval_phi_for_edge src vals h`
  >- (simp[] >> first_x_assum irule >> fs[]) >>
  PairCases_on `x` >> simp[] >>
  first_x_assum irule >> fs[] >>
  rpt gen_tac >> simp[const_lookup_def, FLOOKUP_UPDATE] >>
  IF_CASES_TAC >- (simp[] >> metis_tac[m2v_sccp_phi_no_label]) >>
  fs[const_lookup_def]
QED

Theorem m2v_sccp_edge_no_labels[local]:
  fn_inst_wf fn /\ (!v lbl. const_lookup lat.sl_vals v <> CL_Label lbl) ==>
  !v lbl. const_lookup (sccp_edge_transfer fn src dst lat).sl_vals v <>
          CL_Label lbl
Proof
  strip_tac >> simp[sccp_edge_transfer_def] >> IF_CASES_TAC
  >- simp[sccp_bottom_def, const_lookup_def] >>
  irule m2v_sccp_phi_fold_no_labels >> simp[] >>
  Cases_on `lookup_block dst fn.fn_blocks` >> simp[] >>
  fs[EVERY_MEM, fn_inst_wf_def] >>
  metis_tac[venomExecPropsTheory.lookup_block_MEM]
QED

Theorem sccp_analysis_no_labels:
  wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn ==>
  (!l i v lbl. const_lookup (df_at sccp_bottom (sccp_df_analyze fn) l i).sl_vals v <>
               CL_Label lbl) /\
  (!l v lbl. const_lookup (df_boundary sccp_bottom (sccp_df_analyze fn) l).sl_vals v <>
             CL_Label lbl)
Proof
  strip_tac >>
  qabbrev_tac `P = \lat. !v lbl. const_lookup lat.sl_vals v <> CL_Label lbl` >>
  `P sccp_bottom /\ P (sccp_bottom with sl_executable := T)` by
    simp[Abbr `P`, sccp_bottom_def, const_lookup_def] >>
  `!a b. P a /\ P b ==> P (sccp_join a b)` by
    (simp[Abbr `P`, const_lookup_sccp_join] >> rpt strip_tac >>
     Cases_on `const_lookup a.sl_vals v` >>
     Cases_on `const_lookup b.sl_vals v` >> gvs[const_meet_def, AllCaseEqs()]) >>
  `!i lat. MEM i (fn_insts fn) /\ P lat ==> P (sccp_transfer_inst fn i lat)` by
    (simp[Abbr `P`] >> rpt strip_tac >>
     `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
     `inst_shape_ok_at ShapeO2 i` by fs[fn_shape_ok_at_def, EVERY_MEM] >>
     metis_tac[m2v_sccp_transfer_no_labels]) >>
  `!src dst lat. P lat ==> P (sccp_edge_transfer fn src dst lat)` by
    (simp[Abbr `P`] >> metis_tac[m2v_sccp_edge_no_labels]) >>
  `df_values_valid P (SND (While$WHILE (\p. FST p <> []) (sccp_worklist_step fn)
    ((case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]),
     init_df_state sccp_bottom (fn_labels fn))))` by
    (irule m2v_sccp_worklist_valid >> simp[]) >>
  `!k v. FLOOKUP (sccp_df_analyze fn).ds_inst k = SOME v ==> P v` by
    (rewrite_tac[sccp_analysis_worklist] >> match_mp_tac m2v_sccp_populate_valid >> simp[]) >>
  `!k v. FLOOKUP (sccp_df_analyze fn).ds_boundary k = SOME v ==> P v` by
    (rewrite_tac[sccp_analysis_worklist, df_populate_inst_boundary] >>
     fs[df_values_valid_def]) >>
  `(!l i. P (df_at sccp_bottom (sccp_df_analyze fn) l i)) /\
    (!l. P (df_boundary sccp_bottom (sccp_df_analyze fn) l))` by
    (simp[df_at_def, df_boundary_def] >> rpt strip_tac >>
     CASE_TAC >> simp[] >> metis_tac[]) >>
  fs[Abbr `P`] >> metis_tac[]
QED

Theorem trial_sccp_subst_label[local]:
  const_subst_op vals op = Label l <=> op = Label l
Proof
  Cases_on `op` >> simp[const_subst_op_def] >> CASE_TAC >> simp[]
QED

Theorem trial_sccp_subst_labels[local]:
  MEM (Label l) (MAP (const_subst_op vals) ops) <=> MEM (Label l) ops
Proof
  simp[MEM_MAP] >> metis_tac[trial_sccp_subst_label]
QED

Theorem trial_sccp_terminator_targets[local]:
  inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ is_terminator i.inst_opcode /\
  lat.sl_executable /\
  (!v lbl. const_lookup lat.sl_vals v <> CL_Label lbl) /\
  MEM l (get_successors (sccp_inst lat.sl_vals i)) ==>
  l IN FDOM (sccp_transfer_inst fn i lat).sl_targets
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = JMP`
  >- (gvs[inst_wf_def, sccp_inst_def, const_subst_op_def,
           get_successors_mem_label] >>
      simp[sccp_transfer_inst_def, is_terminator_def, FDOM_FUPDATE_LIST]) >>
  Cases_on `i.inst_opcode = JNZ`
  >- (fs[inst_wf_def] >>
      rename1 `i.inst_operands = [cond; Label t; Label f]` >>
      `~is_label_operand cond` by
        (qpat_x_assum `inst_shape_ok_at ShapeO2 i` mp_tac >>
         simp[inst_shape_ok_at_def] >> simp[o2_label_positions_ok_def] >>
         simp[label_positions_ok_def]) >>
      Cases_on `cond` >>
      gvs[const_eval_operand_def, const_subst_op_def, is_label_operand_def] >>
      qpat_x_assum `MEM l _` mp_tac >>
      simp[sccp_inst_def, const_eval_operand_def, const_subst_op_def,
           sccp_transfer_inst_def, get_successors_mem_label,
           is_terminator_def, FDOM_FUPDATE_LIST] >>
      rpt CASE_TAC >> gvs[is_terminator_def]) >>
  Cases_on `i.inst_opcode = DJMP`
  >- (fs[inst_wf_def] >>
      rename1 `i.inst_operands = sel :: dsts` >>
      `~is_label_operand sel` by
        (qpat_x_assum `inst_shape_ok_at ShapeO2 i` mp_tac >>
         simp[inst_shape_ok_at_def] >> simp[o2_label_positions_ok_def]) >>
      `!d. const_eval_operand lat.sl_vals sel <> CL_Label d` by
        (Cases_on `sel` >> gvs[const_eval_operand_def, is_label_operand_def]) >>
      `MEM (Label l) dsts` by
        (qpat_x_assum `MEM l _` mp_tac >>
         simp[sccp_inst_def, get_successors_mem_label, trial_sccp_subst_labels,
              trial_sccp_subst_label] >>
         metis_tac[is_label_operand_def, trial_sccp_subst_label]) >>
      simp[sccp_transfer_inst_def, is_terminator_def] >>
      Cases_on `const_eval_operand lat.sl_vals sel` >>
      gvs[FDOM_FUPDATE_LIST, MEM_MAP, MEM_FILTER] >>
      disj2_tac >> qexists_tac `(l,())` >> simp[] >>
      qexists_tac `SOME l` >> simp[] >>
      qexists_tac `Label l` >> simp[venomStateTheory.get_label_def]) >>
  `EVERY (\op. ~is_label_operand op) i.inst_operands` by
    (qpat_x_assum `inst_shape_ok_at ShapeO2 i` mp_tac >>
     simp[inst_shape_ok_at_def] >>
     Cases_on `i.inst_opcode` >> gvs[is_terminator_def] >>
     PURE_ONCE_REWRITE_TAC [o2_label_positions_ok_def] >>
     ASM_REWRITE_TAC [pairTheory.pair_case_thm] >> BETA_TAC >>
     PURE_ONCE_REWRITE_TAC [opcode_case_def] >>
     PURE_ONCE_REWRITE_TAC [label_positions_ok_def] >>
     ASM_REWRITE_TAC [pairTheory.pair_case_thm] >> BETA_TAC >>
     PURE_ONCE_REWRITE_TAC [opcode_case_def] >> simp[]) >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> ASSERT /\
   i.inst_opcode <> ASSERT_UNREACHABLE` by
    (Cases_on `i.inst_opcode` >> gvs[is_terminator_def]) >>
  gvs[sccp_inst_def, get_successors_mem_label, trial_sccp_subst_labels,
      EVERY_MEM] >>
  metis_tac[is_label_operand_def]
QED

Theorem trial_sccp_boundary_unreachable[local]:
  wf_function fn /\ ~MEM lbl (cfg_analyze fn).cfg_dfs_pre ==>
  df_boundary sccp_bottom (sccp_df_analyze fn) lbl = sccp_bottom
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
  qabbrev_tac `P = \p. EVERY (\l. MEM l (cfg_analyze fn).cfg_dfs_pre) (FST p) /\
    df_boundary sccp_bottom (SND p) lbl = sccp_bottom` >>
  `P (queue,initial)` by
    (simp[Abbr `P`, Abbr `queue`, Abbr `initial`] >> conj_tac
     >- (Cases_on `fn_entry_label fn` >> simp[entry_label_in_dfs_pre]) >>
     simp[df_boundary_def, init_df_state_def] >> CASE_TAC >> simp[] >>
     metis_tac[foldl_fempty_val]) >>
  `!l st. l <> lbl ==> df_boundary sccp_bottom (process l st) lbl =
    df_boundary sccp_bottom st lbl` by
    (rpt strip_tac >> simp[Abbr `process`, Once sccp_process_eq] >>
     pairarg_tac >> simp[] >>
     IF_CASES_TAC >> simp[df_boundary_def, FLOOKUP_UPDATE]) >>
  `!p. P p /\ FST p <> [] ==> P (wl_step changed process deps p)` by
    (Cases >> rename1 `FST (todo,st) <> []` >> Cases_on `todo` >>
     simp[Abbr `P`, wl_step_def] >> rpt strip_tac >>
     `h <> lbl` by metis_tac[] >>
     `EVERY (\l. MEM l (cfg_analyze fn).cfg_dfs_pre) (deps h)` by
       simp[Abbr `deps`, cfg_dfs_pre_succs_closed] >>
     IF_CASES_TAC >> simp[]) >>
  `P result` by
    (qspecl_then [`changed`, `process`, `deps`, `queue`, `initial`, `P`]
      mp_tac wl_iterate_exit_invariant >>
     impl_tac >- (conj_tac >- metis_tac[] >> simp[]) >>
     fs[Abbr `result`]) >>
  `df_boundary sccp_bottom (SND result) lbl = sccp_bottom` by fs[Abbr `P`] >>
  rewrite_tac[sccp_analysis_worklist, df_populate_inst_boundary] >>
  fs[Abbr `initial`, Abbr `queue`, df_boundary_def, df_populate_inst_boundary]
QED

Theorem trial_sccp_entry_reachable[local]:
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  (df_at sccp_bottom (sccp_df_analyze fn) lbl 0).sl_executable ==>
  MEM lbl (cfg_analyze fn).cfg_dfs_pre
Proof
  strip_tac >> CCONTR_TAC >>
  `fn_entry_label fn <> SOME lbl` by metis_tac[entry_label_in_dfs_pre] >>
  `!p. MEM p (cfg_preds_of (cfg_analyze fn) lbl) ==>
       ~MEM p (cfg_analyze fn).cfg_dfs_pre` by
    (rpt strip_tac >>
     `MEM lbl (cfg_succs_of (cfg_analyze fn) p)` by simp[cfg_edge_symmetry_uncond] >>
     drule cfg_dfs_pre_succs_closed >>
     disch_then (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `lbl` mp_tac) >> simp[]) >>
  `!p. MEM p (cfg_preds_of (cfg_analyze fn) lbl) ==>
       sccp_edge_transfer fn p lbl (df_boundary sccp_bottom (sccp_df_analyze fn) p)
       = sccp_bottom` by
    (rpt strip_tac >>
     `df_boundary sccp_bottom (sccp_df_analyze fn) p = sccp_bottom` by
       metis_tac[trial_sccp_boundary_unreachable] >>
     simp[sccp_edge_transfer_def, sccp_bottom_def]) >>
  `!xs:string list. FOLDL sccp_join sccp_bottom (MAP (K sccp_bottom) xs) =
     sccp_bottom` by (Induct >> simp[sccp_join_bottom_bottom]) >>
  `sccp_joined fn (sccp_df_analyze fn) lbl = sccp_bottom` by
    (simp[sccp_joined_def] >>
     qabbrev_tac `nbrs = cfg_preds_of (cfg_analyze fn) lbl` >>
     `MAP (\nbr. sccp_edge_transfer fn nbr lbl
                 (df_boundary sccp_bottom (sccp_df_analyze fn) nbr)) nbrs =
       MAP (K sccp_bottom) nbrs` by
       (irule MAP_CONG >> simp[]) >>
     Cases_on `fn_entry_label fn` >> gvs[] >>
     Cases_on `nbrs` >> simp[sccp_join_bottom_bottom]) >>
  Cases_on `df_fold_block Forward (sccp_transfer_inst fn) lbl bb.bb_instructions
      (sccp_joined fn (sccp_df_analyze fn) lbl)` >>
  drule_all sccp_fold_df_at >> strip_tac >> fs[sccp_bottom_def]
QED

Theorem trial_sccp_executable_at[local]:
  wf_function fn /\ lookup_block p fn.fn_blocks = SOME bb /\
  MEM p (cfg_analyze fn).cfg_dfs_pre /\
  (df_at sccp_bottom (sccp_df_analyze fn) p 0).sl_executable ==>
  !n. n <= LENGTH bb.bb_instructions ==>
      (df_at sccp_bottom (sccp_df_analyze fn) p n).sl_executable
Proof
  strip_tac >> Induct >> simp[] >> strip_tac >>
  drule_all sccp_intra_fwd >> simp[sccp_transfer_executable]
QED

Theorem sccp_executable_output_edge:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn_shape_ok_at ShapeO2 fn /\ sccp_function fn = SOME g /\
  fn_cfg_edge g p l /\ (df_at sccp_bottom (sccp_df_analyze fn) p 0).sl_executable
  ==> FLOOKUP (df_boundary sccp_bottom (sccp_df_analyze fn) p).sl_targets l <> NONE
Proof
  strip_tac >>
  `?bb. MEM bb fn.fn_blocks /\ bb.bb_label = p /\
    MEM l (bb_succs (sccp_transform_block fn bb))` by
    (qpat_x_assum `fn_cfg_edge g p l` mp_tac >>
     drule scfg_sccp_blocks >> rpt strip_tac >> gvs[fn_cfg_edge_def, MEM_MAP, scfg_sccp_block_image] >>
     metis_tac[]) >>
  `lookup_block p fn.fn_blocks = SOME bb` by metis_tac[wf_lookup_block] >>
  `MEM p (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[trial_sccp_entry_reachable] >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by
    metis_tac[wf_function_bb_well_formed, bb_well_formed_def] >>
  qabbrev_tac `n = PRE (LENGTH bb.bb_instructions)` >>
  `n < LENGTH bb.bb_instructions /\ SUC n = LENGTH bb.bb_instructions` by
    (simp[Abbr `n`] >> Cases_on `bb.bb_instructions` >> gvs[]) >>
  `(df_at sccp_bottom (sccp_df_analyze fn) p n).sl_executable` by
    (irule trial_sccp_executable_at >> simp[] >> metis_tac[]) >>
  qabbrev_tac `lat = df_at sccp_bottom (sccp_df_analyze fn) p n` >>
  qabbrev_tac `i = LAST bb.bb_instructions` >>
  `MEM i bb.bb_instructions` by
    (simp[Abbr `i`, LAST_EL] >> simp[MEM_EL] >> metis_tac[]) >>
  `inst_wf i /\ inst_shape_ok_at ShapeO2 i` by
    (fs[fn_inst_wf_def, fn_shape_ok_at_def, EVERY_MEM] >>
     metis_tac[MEM_fn_insts]) >>
  `MEM l (get_successors (sccp_inst lat.sl_vals i))` by
    (mp_tac (Q.INST [`f` |-> `fn`, `bb` |-> `bb`] sccp_last_index) >>
     simp[Abbr `n`, Abbr `lat`, Abbr `i`] >> strip_tac >>
     qpat_x_assum `MEM l (bb_succs _)` mp_tac >>
     Cases_on `(sccp_transform_block fn bb).bb_instructions` >>
     gvs[bb_succs_def]) >>
  `l IN FDOM (sccp_transfer_inst fn i lat).sl_targets` by
    (irule trial_sccp_terminator_targets >> simp[] >>
     fs[Abbr `i`, Abbr `lat`] >>
     metis_tac[sccp_analysis_no_labels]) >>
  `df_at sccp_bottom (sccp_df_analyze fn) p (SUC n) =
    sccp_transfer_inst fn i lat` by
    (qspecl_then [`fn`,`p`,`bb`,`n`] mp_tac sccp_intra_fwd >> simp[Abbr `lat`, Abbr `i`, Abbr `n`, LAST_EL]) >>
  drule_all sccp_boundary_fixpoint >> strip_tac >>
  `l IN FDOM (df_boundary sccp_bottom (sccp_df_analyze fn) p).sl_targets` by
    (qpat_x_assum `df_boundary _ _ _ = sccp_join _ _`
       (mp_tac o AP_TERM ``\a. FDOM a.sl_targets``) >>
     PURE_ONCE_REWRITE_TAC [GSYM (ASSUME ``SUC n = LENGTH bb.bb_instructions``)] >>
     simp[sccp_join_def] >> metis_tac[pred_setTheory.IN_UNION]) >>
  fs[flookup_thm]
QED

Theorem trial_sccp_fold_join_executable[local]:
  !es a. (a.sl_executable \/ ?e. MEM e es /\ e.sl_executable) ==>
    (FOLDL sccp_join a es).sl_executable
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> gvs[sccp_join_def] >> metis_tac[]
QED

Theorem trial_sccp_entry_executable[local]:
  wf_function fn /\ fn_entry_label fn = SOME e ==>
  (df_at sccp_bottom (sccp_df_analyze fn) e 0).sl_executable
Proof
  strip_tac >>
  `MEM e (cfg_analyze fn).cfg_dfs_pre` by metis_tac[entry_label_in_dfs_pre] >>
  `MEM e (fn_labels fn)` by metis_tac[cfg_dfs_pre_subset_fn_labels] >>
  `?bb. lookup_block e fn.fn_blocks = SOME bb` by
    metis_tac[lookup_block_exists, fn_labels_def] >>
  drule_all sccp_inter_fwd >>
  simp[sccp_joined_def, sccp_join_def]
QED

Theorem trial_sccp_boundary_executable[local]:
  wf_function fn /\ lookup_block p fn.fn_blocks = SOME bb /\
  (df_at sccp_bottom (sccp_df_analyze fn) p 0).sl_executable ==>
  (df_boundary sccp_bottom (sccp_df_analyze fn) p).sl_executable
Proof
  strip_tac >>
  `MEM p (cfg_analyze fn).cfg_dfs_pre` by metis_tac[trial_sccp_entry_reachable] >>
  `(df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH bb.bb_instructions)).sl_executable` by
    metis_tac[trial_sccp_executable_at, arithmeticTheory.LESS_EQ_REFL] >>
  drule_all sccp_boundary_fixpoint >>
  disch_then (mp_tac o AP_TERM ``\a. a.sl_executable``) >>
  simp[sccp_join_def]
QED

Theorem trial_sccp_output_edge_in_input[local]:
  wf_function fn /\ fn_inst_wf fn /\ sccp_function fn = SOME g /\
  fn_cfg_edge g p l ==> fn_cfg_edge fn p l
Proof
  strip_tac >>
  `wf_function g` by metis_tac[scfg_sccp_wf] >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels g)` by fs[wf_function_def] >>
  metis_tac[fn_cfg_edge_iff_fn_succ, scfg_sccp_succ_subset]
QED

Theorem trial_sccp_output_edge_step[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn_shape_ok_at ShapeO2 fn /\ sccp_function fn = SOME g /\
  fn_cfg_edge g p l /\ (df_at sccp_bottom (sccp_df_analyze fn) p 0).sl_executable
  ==> (df_at sccp_bottom (sccp_df_analyze fn) l 0).sl_executable
Proof
  strip_tac >>
  `fn_cfg_edge fn p l` by metis_tac[trial_sccp_output_edge_in_input] >>
  `?bb. lookup_block p fn.fn_blocks = SOME bb` by
    (fs[fn_cfg_edge_def] >> metis_tac[wf_lookup_block]) >>
  `?lb. lookup_block l fn.fn_blocks = SOME lb` by metis_tac[fn_cfg_edge_target_block] >>
  `MEM p (cfg_analyze fn).cfg_dfs_pre` by metis_tac[trial_sccp_entry_reachable] >>
  `MEM l (cfg_analyze fn).cfg_dfs_pre` by metis_tac[fn_cfg_edge_in_dfs_pre] >>
  `MEM p (cfg_preds_of (cfg_analyze fn) l)` by
    metis_tac[fn_cfg_edge_succs, cfg_edge_symmetry_uncond] >>
  `FLOOKUP (df_boundary sccp_bottom (sccp_df_analyze fn) p).sl_targets l <> NONE` by
    metis_tac[sccp_executable_output_edge] >>
  `(df_boundary sccp_bottom (sccp_df_analyze fn) p).sl_executable` by
    metis_tac[trial_sccp_boundary_executable] >>
  qabbrev_tac `edges = MAP (\src. sccp_edge_transfer fn src l
     (df_boundary sccp_bottom (sccp_df_analyze fn) src))
       (cfg_preds_of (cfg_analyze fn) l)` >>
  qabbrev_tac `edge = sccp_edge_transfer fn p l (df_boundary sccp_bottom (sccp_df_analyze fn) p)` >>
  `edge.sl_executable` by
    simp[Abbr `edge`, sccp_edge_transfer_def, sccp_edge_phis_executable] >>
  `MEM edge edges` by
    (simp[Abbr `edge`, Abbr `edges`, MEM_MAP] >> metis_tac[]) >>
  `edges <> []` by metis_tac[MEM] >>
  `(FOLDL sccp_join sccp_bottom edges).sl_executable` by
    metis_tac[trial_sccp_fold_join_executable] >>
  qsuff_tac `(sccp_joined fn (sccp_df_analyze fn) l).sl_executable`
  >- metis_tac[sccp_inter_fwd] >>
  simp_tac std_ss [sccp_joined_def, LET_THM] >>
  qpat_assum `Abbrev (edges = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `edges` >> gvs[] >>
  Cases_on `fn_entry_label fn` >> simp[] >>
  IF_CASES_TAC >> simp[sccp_join_def]
QED

Theorem sccp_output_reachable_executable:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn_shape_ok_at ShapeO2 fn /\ sccp_function fn = SOME g /\
  fn_reachable g p ==>
  (df_at sccp_bottom (sccp_df_analyze fn) p 0).sl_executable
Proof
  strip_tac >>
  fs[fn_reachable_def] >>
  `fn_entry_label fn = SOME entry` by metis_tac[scfg_sccp_entry] >>
  qpat_x_assum `fn_entry_label fn = SOME entry` mp_tac >>
  qpat_x_assum `RTC (fn_cfg_edge g) entry p` mp_tac >>
  qid_spec_tac `p` >> qid_spec_tac `entry` >>
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >> rpt strip_tac
  >- metis_tac[trial_sccp_entry_executable] >>
  metis_tac[trial_sccp_output_edge_step]
QED

Theorem trial_sccp_fold_exec:
  !is a. (FOLDL (\lat i. sccp_transfer_inst fn i lat) a is).sl_executable =
         a.sl_executable
Proof
  Induct >> simp[sccp_transfer_executable]
QED

Theorem trial_sccp_df_prefix[local]:
  wf_function fn /\ lookup_block p fn.fn_blocks = SOME bb /\
  MEM p (cfg_analyze fn).cfg_dfs_pre ==>
  !n. n <= LENGTH bb.bb_instructions ==>
      df_at sccp_bottom (sccp_df_analyze fn) p n =
      FOLDL (\lat i. sccp_transfer_inst fn i lat)
        (df_at sccp_bottom (sccp_df_analyze fn) p 0) (TAKE n bb.bb_instructions)
Proof
  strip_tac >> Induct >> simp[] >> strip_tac >>
  qspecl_then [`fn`,`p`,`bb`,`n`] mp_tac sccp_intra_fwd >>
  simp[rich_listTheory.TAKE_SUC_BY_TAKE, FOLDL_SNOC]
QED

Theorem trial_sccp_df_slice:
  wf_function fn /\ lookup_block p fn.fn_blocks = SOME bb /\
  MEM p (cfg_analyze fn).cfg_dfs_pre /\ bb.bb_instructions = pre ++ xs ==>
  !n. n <= LENGTH xs ==>
    df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH pre + n) =
    FOLDL (\lat i. sccp_transfer_inst fn i lat)
      (df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH pre)) (TAKE n xs)
Proof
  strip_tac >> rpt strip_tac >>
  mp_tac trial_sccp_df_prefix >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (fn th => mp_tac (Q.SPEC `LENGTH (pre:instruction list) + n` th) >> mp_tac (Q.SPEC `LENGTH (pre:instruction list)` th)) >>
  simp[rich_listTheory.TAKE_APPEND, TAKE_LENGTH_TOO_LONG, rich_listTheory.TAKE_LENGTH_APPEND,
       rich_listTheory.FOLDL_APPEND, arithmeticTheory.ADD_SUB, arithmeticTheory.LESS_EQ_ADD]
QED

Theorem trial_sccp_df_below_slice:
  wf_function fn /\ lookup_block p fn.fn_blocks = SOME bb /\
  MEM p (cfg_analyze fn).cfg_dfs_pre /\ bb.bb_instructions = pre ++ xs /\
  (df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH pre)).sl_executable /\ a.sl_executable /\
  (!x. const_meet (const_lookup (df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH pre)).sl_vals x)
         (const_lookup a.sl_vals x) =
         const_lookup (df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH pre)).sl_vals x) ==>
  !n. n <= LENGTH xs ==>
      !x. const_meet
        (const_lookup (df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH pre + n)).sl_vals x)
        (const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a (TAKE n xs)).sl_vals x) =
        const_lookup (df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH pre + n)).sl_vals x
Proof
  strip_tac >> rpt strip_tac >>
  `df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH pre + n) =
    FOLDL (\lat i. sccp_transfer_inst fn i lat)
      (df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH pre)) (TAKE n xs)` by
    (mp_tac trial_sccp_df_slice >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspec_then `n` mp_tac) >> simp[]) >>
  simp[] >>
  qspecl_then [`TAKE n xs`,`fn`,
    `df_at sccp_bottom (sccp_df_analyze fn) p (LENGTH pre)`,`a`]
    mp_tac sccp_transfer_fold_vals_mono >> simp[]
QED

Theorem trial_sccp_fold_last[local]:
  is <> [] ==>
  FOLDL (\lat i. sccp_transfer_inst fn i lat) a is =
  sccp_transfer_inst fn (LAST is)
    (FOLDL (\lat i. sccp_transfer_inst fn i lat) a (TAKE (PRE (LENGTH is)) is))
Proof
  Cases_on `is` using SNOC_CASES >>
  simp[FOLDL_SNOC, rich_listTheory.TAKE_SNOC]
QED

Theorem trial_sccp_jmp_run:
  is <> [] /\ (LAST is).inst_opcode = JMP /\ (LAST is).inst_operands = [Label v] /\
  a.sl_executable ==>
  FLOOKUP (FOLDL (\lat i. sccp_transfer_inst fn i lat) a is).sl_targets v <> NONE
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `a` |-> `a`, `is` |-> `is`] trial_sccp_fold_last) >>
  simp[] >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[Once sccp_transfer_inst_def, trial_sccp_fold_exec, is_terminator_def, FDOM_FUPDATE_LIST, flookup_thm]
QED

Theorem trial_sccp_forced_jnz[local]:
  i.inst_opcode = JNZ /\ i.inst_operands = [cond; Label t; Label f] /\ t <> f /\
  runlat.sl_executable /\ FDOM (sccp_transfer_inst fn i runlat).sl_targets = {w} /\
  (!x. const_meet (const_lookup lat.sl_vals x) (const_lookup runlat.sl_vals x) =
       const_lookup lat.sl_vals x) ==>
  MEM w (get_successors (sccp_inst lat.sl_vals i))
Proof
  strip_tac >>
  `?c. const_eval_operand runlat.sl_vals cond = CL_Const c /\
       w = (if c <> 0w then t else f)` by
    (qpat_x_assum `FDOM _ = _` mp_tac >>
     simp[sccp_transfer_inst_def, is_terminator_def, FDOM_FUPDATE_LIST] >>
     Cases_on `const_eval_operand runlat.sl_vals cond` >>
     simp[pred_setTheory.EXTENSION] >> rpt strip_tac >>
     metis_tac[]) >>
  `const_meet (const_eval_operand lat.sl_vals cond) (CL_Const c) =
    const_eval_operand lat.sl_vals cond` by
    metis_tac[trial_const_operand_mono] >>
  fs[const_below_const] >>
  Cases_on `cond` >>
  gvs[const_eval_operand_def, const_subst_op_def] >>
  simp[sccp_inst_def, const_subst_op_def, get_successors_mem_label, is_terminator_def] >>
  rpt CASE_TAC >> gvs[is_terminator_def]
QED

Theorem trial_sccp_forced_from_suffix:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ fn_shape_ok_at ShapeO2 fn /\
  sccp_function fn = SOME g /\ fn_reachable g v /\
  lookup_block v fn.fn_blocks = SOME vb /\ vb.bb_instructions = pre ++ xs /\ xs <> [] /\
  (LAST xs).inst_opcode = JNZ /\
  a.sl_executable /\ FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat) a
                             xs).sl_targets = {w} /\
  (!x. const_meet (const_lookup (df_at sccp_bottom (sccp_df_analyze fn) v (LENGTH pre)).sl_vals x)
         (const_lookup a.sl_vals x) =
         const_lookup (df_at sccp_bottom (sccp_df_analyze fn) v (LENGTH pre)).sl_vals x) ==>
  fn_cfg_edge g v w
Proof
  strip_tac >>
  `(df_at sccp_bottom (sccp_df_analyze fn) v 0).sl_executable` by
    metis_tac[sccp_output_reachable_executable] >>
  `MEM v (cfg_analyze fn).cfg_dfs_pre` by metis_tac[trial_sccp_entry_reachable] >>
  qabbrev_tac `k = PRE (LENGTH xs)` >>
  qabbrev_tac `n = LENGTH pre + k` >>
  `k < LENGTH xs` by (fs[Abbr `k`] >> Cases_on `xs` >> gvs[]) >>
  `(df_at sccp_bottom (sccp_df_analyze fn) v (LENGTH pre)).sl_executable` by
    (irule trial_sccp_executable_at >> simp[] >> qexists_tac `vb` >> simp[]) >>
  qabbrev_tac `i = LAST xs` >>
  qabbrev_tac `runlat = FOLDL (\lat i. sccp_transfer_inst fn i lat) a
     (TAKE k xs)` >>
  qabbrev_tac `lat = df_at sccp_bottom (sccp_df_analyze fn) v n` >>
  `runlat.sl_executable` by simp[Abbr `runlat`, trial_sccp_fold_exec] >>
  `lat.sl_executable` by
    (mp_tac (Q.INST [`p` |-> `v`, `bb` |-> `vb`] trial_sccp_df_slice) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspec_then `k` mp_tac) >>
     simp[Abbr `lat`, Abbr `n`, arithmeticTheory.LESS_IMP_LESS_OR_EQ, trial_sccp_fold_exec] >>
     strip_tac >> simp[]) >>
  `MEM vb fn.fn_blocks /\ vb.bb_label = v` by
    metis_tac[venomExecPropsTheory.lookup_block_MEM, venomExecPropsTheory.lookup_block_label] >>
  `MEM i vb.bb_instructions` by simp[Abbr `i`, rich_listTheory.MEM_LAST_NOT_NIL] >>
  `inst_wf i /\ inst_shape_ok_at ShapeO2 i` by
    (fs[fn_inst_wf_def, fn_shape_ok_at_def, EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  `?cond t f. i.inst_operands = [cond; Label t; Label f] /\ t <> f` by
    (gvs[inst_wf_def] >> rename1 `i.inst_operands = [cond; Label t; Label f]` >>
     qpat_x_assum `inst_shape_ok_at ShapeO2 i` mp_tac >>
     simp[inst_shape_ok_at_def] >> simp[o2_label_positions_ok_def] >>
     simp[label_positions_ok_def]) >>
  `FDOM (sccp_transfer_inst fn i runlat).sl_targets = {w}` by
    (mp_tac (Q.INST [`is` |-> `xs`] trial_sccp_fold_last) >>
     simp[Abbr `runlat`, Abbr `k`, Abbr `i`] >>
     disch_then (fn th => fs[th])) >>
  `!x. const_meet (const_lookup lat.sl_vals x) (const_lookup runlat.sl_vals x) =
       const_lookup lat.sl_vals x` by
    (simp[Abbr `lat`, Abbr `runlat`] >>
     mp_tac (Q.INST [`p` |-> `v`, `bb` |-> `vb`] trial_sccp_df_below_slice) >>
     simp[Abbr `n`] >> disch_then (qspec_then `k` mp_tac) >>
     simp[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  `MEM w (get_successors (sccp_inst lat.sl_vals i))` by
    metis_tac[trial_sccp_forced_jnz] >>
  `MEM (sccp_transform_block fn vb) g.fn_blocks` by
    (drule scfg_sccp_blocks >> simp[MEM_MAP] >> metis_tac[]) >>
  simp[fn_cfg_edge_def] >>
  qexists_tac `sccp_transform_block fn vb` >> simp[scfg_sccp_block_image] >>
  `n = PRE (LENGTH vb.bb_instructions)` by
    (fs[Abbr `n`, Abbr `k`] >> Cases_on `xs` >> gvs[]) >>
  mp_tac (Q.INST [`f` |-> `fn`,`bb` |-> `vb`] sccp_last_index) >>
  simp[Abbr `i`, Abbr `lat`, rich_listTheory.LAST_APPEND_NOT_NIL] >>
  strip_tac >> fs[bb_succs_def] >>
  Cases_on `(sccp_transform_block fn vb).bb_instructions` >> gvs[]
QED

Theorem trial_sccp_forced_from_start[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ fn_shape_ok_at ShapeO2 fn /\
  sccp_function fn = SOME g /\ fn_reachable g v /\
  lookup_block v fn.fn_blocks = SOME vb /\ vb.bb_instructions <> [] /\
  (LAST vb.bb_instructions).inst_opcode = JNZ /\
  a.sl_executable /\ FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat) a
                             vb.bb_instructions).sl_targets = {w} /\
  (!x. const_meet (const_lookup (df_at sccp_bottom (sccp_df_analyze fn) v 0).sl_vals x)
         (const_lookup a.sl_vals x) =
         const_lookup (df_at sccp_bottom (sccp_df_analyze fn) v 0).sl_vals x) ==>
  fn_cfg_edge g v w
Proof
  strip_tac >> irule trial_sccp_forced_from_suffix >> simp[] >>
  qexistsl_tac [`a`,`fn`,`[]`,`vb`,`vb.bb_instructions`] >> simp[]
QED

Theorem sccp_branch_forces_output_edge:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ fn_shape_ok_at ShapeO2 fn /\
  sccp_function fn = SOME g /\ fn_reachable g u /\ fn_reachable g v /\
  branch_forces F fn u v w ==> fn_cfg_edge g v w
Proof
  strip_tac >>
  qpat_x_assum `branch_forces _ _ _ _ _` mp_tac >>
  simp[branch_forces_def] >> strip_tac >>
  Cases_on `u = v` >> fs[]
  >- (irule trial_sccp_forced_from_start >> simp[] >>
      qexistsl [`sccp_bottom with sl_executable := T`,`fn`,`vb`] >>
      simp[sccp_bottom_def, const_lookup_def, const_meet_top_identity]) >>
  `(df_at sccp_bottom (sccp_df_analyze fn) u 0).sl_executable /\
   (df_at sccp_bottom (sccp_df_analyze fn) v 0).sl_executable` by
    metis_tac[sccp_output_reachable_executable] >>
  `MEM u (cfg_analyze fn).cfg_dfs_pre /\ MEM v (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[trial_sccp_entry_reachable] >>
  `MEM ub fn.fn_blocks /\ ub.bb_label = u` by
    metis_tac[venomExecPropsTheory.lookup_block_MEM, venomExecPropsTheory.lookup_block_label] >>
  `fn_cfg_edge fn u v` by
    (simp[fn_cfg_edge_def] >> qexists_tac `ub` >> simp[] >>
     Cases_on `ub.bb_instructions` >> gvs[bb_succs_def, get_successors_mem_label, is_terminator_def]) >>
  `MEM u (cfg_preds_of (cfg_analyze fn) v)` by
    metis_tac[fn_cfg_edge_succs, cfg_edge_symmetry_uncond] >>
  qabbrev_tac `start = sccp_bottom with sl_executable := T` >>
  qabbrev_tac `runu = FOLDL (\lat i. sccp_transfer_inst fn i lat) start ub.bb_instructions` >>
  qabbrev_tac `exit = df_at sccp_bottom (sccp_df_analyze fn) u (LENGTH ub.bb_instructions)` >>
  qabbrev_tac `bound = df_boundary sccp_bottom (sccp_df_analyze fn) u` >>
  `start.sl_executable` by simp[Abbr `start`] >>
  `runu.sl_executable` by simp[Abbr `runu`, trial_sccp_fold_exec] >>
  `bound.sl_executable` by (simp[Abbr `bound`] >> metis_tac[trial_sccp_boundary_executable]) >>
  `FLOOKUP runu.sl_targets v <> NONE` by
    (simp[Abbr `runu`] >> metis_tac[trial_sccp_jmp_run]) >>
  `exit = FOLDL (\lat i. sccp_transfer_inst fn i lat)
       (df_at sccp_bottom (sccp_df_analyze fn) u 0) ub.bb_instructions` by
    (qspecl_then [`fn`,`u`,`ub`] mp_tac (Q.GENL [`fn`,`p`,`bb`] trial_sccp_df_prefix) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspec_then `LENGTH ub.bb_instructions` mp_tac) >>
     simp[Abbr `exit`]) >>
  `FLOOKUP exit.sl_targets v <> NONE` by metis_tac[trial_sccp_jmp_run] >>
  `bound = sccp_join bound exit` by
    (simp[Abbr `bound`, Abbr `exit`] >> metis_tac[sccp_boundary_fixpoint]) >>
  `FLOOKUP bound.sl_targets v <> NONE` by
    (qpat_x_assum `bound = sccp_join _ _` (mp_tac o AP_TERM ``\a. FDOM a.sl_targets``) >>
     fs[sccp_join_def, flookup_thm] >> metis_tac[pred_setTheory.IN_UNION]) >>
  `!x. const_meet (const_lookup exit.sl_vals x) (const_lookup runu.sl_vals x) =
       const_lookup exit.sl_vals x` by
    (simp[Abbr `runu`, Abbr `exit`] >>
     qspecl_then [`ub.bb_instructions`,`fn`,
       `df_at sccp_bottom (sccp_df_analyze fn) u 0`,`start`]
         mp_tac sccp_transfer_fold_vals_mono >>
     simp[Abbr `start`, const_lookup_def, sccp_bottom_def, const_meet_top_identity]) >>
  `!x. const_meet (const_lookup bound.sl_vals x) (const_lookup runu.sl_vals x) =
       const_lookup bound.sl_vals x` by
    (rpt gen_tac >>
     `const_lookup bound.sl_vals x = const_meet (const_lookup bound.sl_vals x)
          (const_lookup exit.sl_vals x)` by metis_tac[const_lookup_sccp_join] >>
     metis_tac[trial_const_meet_trans, trial_const_meet_below]) >>
  qabbrev_tac `startv = sccp_edge_transfer fn u v runu` >>
  `startv.sl_executable` by simp[Abbr `startv`, sccp_edge_transfer_def, sccp_edge_phis_executable] >>
  `!x. const_meet (const_lookup (sccp_edge_transfer fn u v bound).sl_vals x)
          (const_lookup startv.sl_vals x) =
        const_lookup (sccp_edge_transfer fn u v bound).sl_vals x` by
    (simp[Abbr `startv`] >> metis_tac[sccp_edge_transfer_vals_mono]) >>
  `!x. const_meet (const_lookup (df_at sccp_bottom (sccp_df_analyze fn) v 0).sl_vals x)
          (const_lookup startv.sl_vals x) =
         const_lookup (df_at sccp_bottom (sccp_df_analyze fn) v 0).sl_vals x` by
    (rpt gen_tac >>
     `const_meet (const_lookup (df_at sccp_bottom (sccp_df_analyze fn) v 0).sl_vals x)
         (const_lookup (sccp_edge_transfer fn u v bound).sl_vals x) =
         const_lookup (df_at sccp_bottom (sccp_df_analyze fn) v 0).sl_vals x` by
       (simp[Abbr `bound`] >> metis_tac[sccp_entry_below_predecessor]) >>
     metis_tac[trial_const_meet_trans]) >>
  irule trial_sccp_forced_from_start >> simp[] >>
  qexistsl [`startv`,`fn`,`vb`] >> simp[Abbr `startv`, Abbr `runu`, Abbr `start`]
QED

Theorem trial_sccp_var_site[local]:
  fn_inst_wf f /\ MEM bb f.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  i = EL n bb.bb_instructions /\ ni = EL n (sccp_transform_block f bb).bb_instructions /\
  (i.inst_opcode = ADD \/ i.inst_opcode = INVOKE) /\ MEM (Var w) i.inst_operands /\
  (!c. const_lookup (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals w <>
       CL_Const c) ==>
  ni.inst_opcode = i.inst_opcode /\ MEM (Var w) ni.inst_operands /\
  LENGTH ni.inst_operands = LENGTH i.inst_operands
Proof
  strip_tac >>
  mp_tac (Q.INST [`vals` |-> `(df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals`]
    m2v_sccp_inst_form) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_x_assum `i = EL _ _` kall_tac >> qpat_x_assum `ni = EL _ _` kall_tac >>
  gvs[] >>
  `const_subst_op (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label n).sl_vals (Var w) = Var w` by
    (simp[const_subst_op_def] >> CASE_TAC >> gvs[]) >>
  simp[MEM_MAP] >> metis_tac[]
QED

Theorem trial_sccp_invoke_before[local]:
  wf_function f /\ fn_inst_wf f /\ sccp_function f = SOME g /\
  fn_path_inst_before f path j q i /\ i.inst_opcode = INVOKE /\
  MEM (Var w) i.inst_operands /\
  (!bb n c. const_lookup (df_at sccp_bottom (sccp_df_analyze f) bb n).sl_vals w <>
            CL_Const c) ==>
  ?ni. fn_path_inst_before g path j q ni /\ ni.inst_opcode = INVOKE /\
       MEM (Var w) ni.inst_operands
Proof
  Cases_on `q` >> rename1 `fn_path_inst_before f path j (k,n) i` >>
  strip_tac >>
  drule_all m2v_sccp_site_transport >> strip_tac >>
  qpat_x_assum `fn_path_inst_before f path j (k,n) i` mp_tac >>
  simp[fn_path_inst_before_def] >> strip_tac >>
  mp_tac (Q.INST [`ni` |-> `EL n (sccp_transform_block f bb).bb_instructions`]
    trial_sccp_var_site) >> simp[] >> strip_tac >>
  qexists_tac `EL n (sccp_transform_block f bb).bb_instructions` >>
  simp[] >> metis_tac[]
QED

Theorem trial_sccp_add_witness_forward[local]:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ fn_shape_ok_at ShapeO2 f /\
  sccp_function f = SOME g /\
  (!lbl. MEM lbl path ==> fn_reachable g lbl) /\
  (!bb n w c. m2v_write_member 5 f ao w ==>
    const_lookup (df_at sccp_bottom (sccp_df_analyze f) bb n).sl_vals w <> CL_Const c) /\
  m2v_add_witness 5 f ao path NONE ==>
  m2v_add_witness 6 g ao path NONE
Proof
  strip_tac >>
  qpat_x_assum `m2v_add_witness _ _ _ _ _` mp_tac >>
  simp[m2v_add_witness_def] >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `fn_reachable g w_bb.bb_label` by
    (qpat_x_assum `MEM w_bb.bb_label path \/ _` strip_assume_tac
     >- metis_tac[] >>
     `n < LENGTH path` by decide_tac >>
     `fn_reachable g (EL n path)` by metis_tac[EL_MEM] >>
     Cases_on `branch_forces F f (EL n path) (EL n path) w_bb.bb_label`
     >- metis_tac[sccp_branch_forces_output_edge, fn_reachable_step] >>
     gvs[] >>
     `n - 1 < LENGTH path` by decide_tac >>
     `fn_reachable g (EL (n - 1) path)` by metis_tac[EL_MEM] >>
     metis_tac[sccp_branch_forces_output_edge, fn_reachable_step]) >>
  `?idx. idx < LENGTH w_bb.bb_instructions /\ i = EL idx w_bb.bb_instructions` by
    metis_tac[MEM_EL] >>
  `MEM (Var m) i.inst_operands` by (simp[] >> metis_tac[]) >>
  qabbrev_tac `ni = EL idx (sccp_transform_block f w_bb).bb_instructions` >>
  `ni.inst_opcode = ADD /\ MEM (Var m) ni.inst_operands /\
   LENGTH ni.inst_operands = 2` by
    (mp_tac (Q.INST [`bb` |-> `w_bb`,`n` |-> `idx`,`w` |-> `m`]
       trial_sccp_var_site) >> simp[Abbr `ni`]) >>
  `MEM (sccp_transform_block f w_bb) g.fn_blocks` by
    (drule scfg_sccp_blocks >> simp[MEM_MAP] >> metis_tac[]) >>
  `MEM ni (sccp_transform_block f w_bb).bb_instructions` by
    (`idx < LENGTH (sccp_transform_block f w_bb).bb_instructions` by
       simp[scfg_sccp_block_image] >>
     metis_tac[EL_MEM, markerTheory.Abbrev_def]) >>
  `m2v_write_member 6 g ao m` by metis_tac[m2v_sccp_write_forward] >>
  simp[m2v_add_witness_def] >>
  qexistsl [`sccp_transform_block f w_bb`,`ni`] >>
  simp[scfg_sccp_block_image] >>
  gvs[LENGTH_EQ_NUM_compute] >> metis_tac[]
QED

Theorem m2v_store_line_sccp_carry:
  !fn fn'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    fn_shape_ok_at ShapeO2 fn /\
    sccp_function fn = SOME fn' /\
    m2v_store_line 5 fn ==>
    m2v_store_line 6 fn'
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `m2v_store_line 5 fn` mp_tac >>
  simp[m2v_store_line_def] >> disch_then (mk_asm "old_line") >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_sccp_guard_back >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!bb n w c. m2v_write_member 5 fn ao w ==>
    const_lookup (df_at sccp_bottom (sccp_df_analyze fn) bb n).sl_vals w <> CL_Const c` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`fn` |-> `fn`,`a` |-> `a`,`ao` |-> `ao`,
       `w` |-> `w`,`lbl` |-> `bb`,`j` |-> `n`,`c` |-> `c`]
       m2v_sccp_write_vars_not_const) >> simp[]) >>
  asm_x "old_line" (qspecl_then [`a`,`ao`] mp_tac) >> simp[] >>
  disch_then (mk_asm "old_read") >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_sccp_site_transport >> strip_tac >>
  drule_all (Q.INST [`ni` |-> `EL j bb.bb_instructions`, `nb` |-> `bb`] m2v_sccp_read_site
    |> SIMP_RULE (srw_ss()) []) >>
  disch_then (qx_choose_then `bb0` (qx_choose_then `tail` strip_assume_tac)) >>
  asm_x "old_read" (qspecl_then [`bb0`,`j`,`v`,`tail`,`path`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[m2v_sccp_addr_back, m2v_sccp_alloca_before]) >>
  strip_tac
  >- (disj1_tac >>
      qpat_x_assum `m2v_line_write 5 fn ao _` mp_tac >>
      simp[m2v_line_write_def] >> strip_tac
      >- (`!b n c. const_lookup (df_at sccp_bottom (sccp_df_analyze fn) b n).sl_vals w <> CL_Const c`
          by metis_tac[] >>
          drule_all m2v_sccp_writer_before >> strip_tac >>
          `m2v_write_member 6 fn' ao w` by metis_tac[m2v_sccp_write_forward] >>
          qexistsl [`q`,`ni`] >> simp[m2v_line_write_def] >> metis_tac[]) >>
      `!b n c. const_lookup (df_at sccp_bottom (sccp_df_analyze fn) b n).sl_vals w <> CL_Const c`
        by metis_tac[] >>
      drule_all trial_sccp_invoke_before >> strip_tac >>
      `m2v_write_member 6 fn' ao w` by metis_tac[m2v_sccp_write_forward] >>
      qexistsl [`q`,`ni`] >> simp[m2v_line_write_def] >> metis_tac[]) >>
  disj2_tac >>
  `fn_reachable fn' (HD path)` by metis_tac[fn_reachable_def, RTC_REFL] >>
  `!lbl. MEM lbl path ==> fn_reachable fn' lbl` by
    metis_tac[is_fn_path_all_reachable] >>
  metis_tac[trial_sccp_add_witness_forward]
QED

(* ----- 3. Row 0: compile_copy_sarray_typed's loop forces its body ------ *)

(* The loop branch at count 1 (contextScript:771-797).  u is the block
   current on entry (ASSIGN [Lit 0w] [counter]; JMP [Label cond]), v the
   cond block, w the body.  In any function holding the three blocks,
   branch_forces holds in the pre-walk form (u's tail is the ASSIGN and the
   JMP, v is LT, ISZERO, JNZ), and w has the ADD of dst after MUL, MUL,
   ADD, so no INVOKE before it: the forced arm of the pre-walk witness.
   Row-0 lowering obligation 1, read at the lowering output (before P1). *)
Triviality store_sarray_one_copy_branch:
  !fn ub vb pre ctr lt done a b exit body.
    lookup_block ub.bb_label fn.fn_blocks = SOME ub /\
    lookup_block vb.bb_label fn.fn_blocks = SOME vb /\
    ub.bb_instructions = pre ++
      [mk_inst a ASSIGN [Lit 0w] [ctr];
       mk_inst (a+1) JMP [Label vb.bb_label] []] /\
    vb.bb_instructions =
      [mk_inst b LT [Var ctr; Lit 1w] [lt];
       mk_inst (b+1) ISZERO [Var lt] [done];
       mk_inst (b+2) JNZ [Var done; Label exit; Label body] []] ==>
    branch_forces T fn ub.bb_label vb.bb_label body
Proof
  rpt strip_tac >>
  `ub.bb_label <> vb.bb_label` by
    (strip_tac >>
     `ub = vb` by metis_tac[optionTheory.SOME_11] >>
     pop_assum (mp_tac o AP_TERM ``\bb. (LAST bb.bb_instructions).inst_opcode``) >>
     BETA_TAC >>
     qpat_assum `ub.bb_instructions = _` (PURE_REWRITE_TAC o single) >>
     qpat_assum `vb.bb_instructions = _` (PURE_REWRITE_TAC o single) >>
     simp[LAST_APPEND]) >>
  PURE_REWRITE_TAC [branch_forces_def, LET_THM] >>
  BETA_TAC >>
  qexistsl_tac [`vb`, `[]`, `vb.bb_instructions`] >>
  simp[] >>
  qexistsl_tac [`pre`,
    `[mk_inst a ASSIGN [Lit 0w] [ctr];
      mk_inst (a+1) JMP [Label vb.bb_label] []]`] >>
  simp[] >>
  qpat_assum `lookup_block vb.bb_label fn.fn_blocks = SOME vb`
    (assume_tac o CONV_RULE (LHS_CONV EVAL)) >>
  EVAL_TAC >> fs[] >>
  qpat_assum `vb = SND _` (PURE_REWRITE_TAC o single o GSYM) >>
  qpat_assum `vb.bb_instructions = _` (PURE_REWRITE_TAC o single) >>
  EVAL_TAC >> simp[]
QED

Triviality store_sarray_seal_body_prefix:
  cs_extends st fin ==>
  !back. ?wb ext.
    MEM wb (<|bb_label := fin.cs_current_bb;
              bb_instructions := fin.cs_current_insts ++ back|> :: fin.cs_blocks) /\
    wb.bb_label = st.cs_current_bb /\
    wb.bb_instructions = st.cs_current_insts ++ ext
Proof
  rpt strip_tac >> drule loweringShapeDefsTheory.cs_extends_block_stream >> strip_tac >>
  rename1 `all_blocks fin = _ ++ [_] ++ later` >>
  rename1 `added_insts st fin = extra ++ _` >>
  `MEM <|bb_label := st.cs_current_bb;
         bb_instructions := st.cs_current_insts ++ extra|> (all_blocks fin)` by
    simp[] >>
  pop_assum mp_tac >>
  PURE_REWRITE_TAC [loweringShapeDefsTheory.all_blocks_def, MEM_APPEND,
                    MEM_REVERSE, MEM, boolTheory.OR_CLAUSES] >>
  strip_tac
  >- (qexistsl_tac [`<|bb_label := st.cs_current_bb;
                      bb_instructions := st.cs_current_insts ++ extra|>`, `extra`] >>
      simp[]) >>
  qexistsl_tac [`<|bb_label := fin.cs_current_bb;
                  bb_instructions := fin.cs_current_insts ++ back|>`, `extra ++ back`] >>
  fs[]
QED

Theorem compile_copy_sarray_typed_forces_body:
  !cenv dst dst_elem src src_elem cs cs'.
    ~(type_memory_bytes cenv dst_elem = type_memory_bytes cenv src_elem /\
      ~is_abi_dynamic cenv.ce_struct_fields dst_elem) /\
    compile_copy_sarray_typed cenv dst dst_elem src src_elem 1 cs = ((), cs') ==>
    ?ub vb wb y.
      MEM ub cs'.cs_blocks /\ MEM vb cs'.cs_blocks /\ MEM wb cs'.cs_blocks /\
      (?pre i post.
         wb.bb_instructions = pre ++ [i] ++ post /\
         EVERY (\l. l.inst_opcode <> INVOKE) pre /\
         i.inst_opcode = ADD /\ i.inst_operands = [dst; Var y]) /\
      !fn. lookup_block ub.bb_label fn.fn_blocks = SOME ub /\
           lookup_block vb.bb_label fn.fn_blocks = SOME vb /\
           lookup_block wb.bb_label fn.fn_blocks = SOME wb ==>
           branch_forces T fn ub.bb_label vb.bb_label wb.bb_label
Proof
  rpt strip_tac >>
  drule_all compile_copy_sarray_typed_loop_layout >> strip_tac >>
  drule aggregate_typed_store_extends >> strip_tac >>
  drule cs_extends_closed_prefix >>
  disch_then (qx_choose_then `after_test` (mp_tac o AP_TERM ``REVERSE : basic_block list -> basic_block list``)) >>
  PURE_REWRITE_TAC [REVERSE_APPEND, REVERSE_REVERSE] >> strip_tac >>
  drule store_sarray_seal_body_prefix >>
  disch_then (qspec_then
    `[mk_inst se.cs_next_id ADD [Var ctr; Lit 1w]
        ["%" ++ toString se.cs_next_var];
      mk_inst (se.cs_next_id+1) ASSIGN
        [Var ("%" ++ toString se.cs_next_var)] [ctr];
      mk_inst (se.cs_next_id+2) JMP [Label cond] []]` strip_assume_tac) >>
  rename1 `body_label = fresh_label_output "typed_sa_body" _` >>
  qabbrev_tac `ub = <|bb_label := cs.cs_current_bb;
    bb_instructions := cs.cs_current_insts ++
      [mk_inst cs.cs_next_id ASSIGN [Lit 0w] [ctr];
       mk_inst (cs.cs_next_id+1) JMP [Label cond] []]|>` >>
  qabbrev_tac `vb = <|bb_label := cond;
    bb_instructions := [mk_inst sc.cs_next_id LT [Var ctr; Lit 1w] [lt];
      mk_inst (sc.cs_next_id+1) ISZERO [Var lt] [done];
      mk_inst (sc.cs_next_id+2) JNZ [Var done; Label exit; Label body_label] []]|>` >>
  `si.cs_blocks = vb :: ub :: cs.cs_blocks` by simp[Abbr `ub`, Abbr `vb`] >>
  qexistsl_tac [`ub`, `vb`, `wb`, `doff`] >> rpt conj_tac
  >- simp[MEM_APPEND]
  >- simp[MEM_APPEND]
  >- (qpat_x_assum `MEM wb (_ :: _)` mp_tac >> simp[])
  >- (qexistsl_tac
        [`[mk_inst sb.cs_next_id MUL [Var ctr; Lit (n2w (type_memory_bytes cenv src_elem))] [so];
           mk_inst (sb.cs_next_id+1) MUL
             [Var ctr; Lit (n2w (type_memory_bytes cenv dst_elem))] [doff];
           mk_inst (sb.cs_next_id+2) ADD [src; Var so] [sp]]`,
         `mk_inst (sb.cs_next_id+3) ADD [dst; Var doff] [dp]`, `ext`] >>
      simp[]) >>
  rpt strip_tac >>
  `wb.bb_label = body_label` by simp[] >>
  pop_assum SUBST1_TAC >>
  match_mp_tac (Q.SPECL [`fn`, `ub`, `vb`, `cs.cs_current_insts`, `ctr`, `lt`,
                         `done`, `cs.cs_next_id`, `sc.cs_next_id`, `exit`, `body_label`]
    store_sarray_one_copy_branch) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- simp[Abbr `ub`, Abbr `vb`]
  >> simp[Abbr `vb`]
QED

(* ----- 5. AffineFolding 3 -> 4 keeps the R1 offsets -------------------- *)

(* A variable at net offset off from ao in the output was at the same
   offset in the input: AF refolds literal chains in place and keeps output
   names. *)
Theorem m2v_af_unaffected:
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB ==>
  af_transform_inst dfg info i = i
Proof
  simp[af_transform_inst_def, af_rewrite_inst_def]
QED

Theorem m2v_af_inst_fixed_iff:
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\ i.inst_opcode <> ASSIGN ==>
  (af_transform_inst dfg info src = i <=> src = i)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (qpat_x_assum `af_transform_inst _ _ _ = _` mp_tac >>
      simp[af_transform_inst_def, AllCaseEqs()] >>
      metis_tac[affineFoldingProofsTheory.af_rewrite_inst_cases]) >>
  gvs[m2v_af_unaffected]
QED

Theorem m2v_af_mem_fixed:
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\ i.inst_opcode <> ASSIGN ==>
  (MEM i (fn_insts (af_transform_function fn)) <=> MEM i (fn_insts fn))
Proof
  strip_tac >> eq_tac >> disch_tac >>
  qspec_then `fn` assume_tac af_transform_fn_insts
  >- (drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
      metis_tac[m2v_af_inst_fixed_iff]) >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP >>
  metis_tac[m2v_af_inst_fixed_iff]
QED

Triviality m2v_af_prefix_lookup:
  wf_ssa fn /\ fn_insts fn = pre ++ tail /\
  ALOOKUP (FOLDL af_compute_info_step [] pre) u = SOME vi ==>
  ALOOKUP (af_compute_fn_var_info fn) u = SOME vi
Proof
  strip_tac >> simp[af_compute_fn_var_info_def, af_compute_var_info_def] >>
  irule af_info_prefix_agrees >> fs[wf_ssa_def,ssa_form_def] >> metis_tac[]
QED

Triviality m2v_af_info_at_output:
  wf_ssa fn /\ ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
  ?pre i tail. fn_insts fn = pre ++ i::tail /\ i.inst_outputs = [v] /\
    ALOOKUP (af_compute_info_step (FOLDL af_compute_info_step [] pre) i) v = SOME vi
Proof
  strip_tac >>
  `MEM v (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))` by
    (CCONTR_TAC >> drule af_info_fold_other >> disch_then (qspec_then `[]` mp_tac) >>
     fs[af_compute_fn_var_info_def,af_compute_var_info_def]) >>
  fs[MEM_FLAT,MEM_MAP] >> rename1 `MEM i (fn_insts fn)` >>
  `?pre tail. fn_insts fn = pre ++ i::tail` by metis_tac[MEM_SPLIT] >>
  `ALOOKUP (af_compute_info_step (FOLDL af_compute_info_step [] pre) i) v = SOME vi` by
    metis_tac[af_info_at_definition] >>
  `~MEM v (FLAT (MAP (\i. i.inst_outputs) pre))` by
    (fs[wf_ssa_def,ssa_form_def,MAP_APPEND,FLAT_APPEND,ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `ALOOKUP (FOLDL af_compute_info_step [] pre) v = NONE` by
    (drule af_info_fold_other >> disch_then (qspec_then `[]` mp_tac) >> simp[]) >>
  qexistsl_tac [`pre`,`i`,`tail`] >> simp[] >>
  Cases_on `i.inst_outputs` >> gvs[af_compute_info_step_def] >>
  Cases_on `t` >> gvs[af_compute_info_step_def]
QED

Triviality m2v_af_info_nondefault_source:
  i.inst_outputs = [v] /\
  ALOOKUP (af_compute_info_step info i) v = SOME (VarInfo (SOME (Var b)) d) /\
  (b <> v \/ d <> 0w) ==>
  ?u e. MEM (Var u) i.inst_operands /\ MEM i.inst_opcode [ADD;SUB;ASSIGN] /\
    vi_lookup info (Var u) = VarInfo (SOME (Var b)) e
Proof
  strip_tac >> fs[af_compute_info_step_def] >> BasicProvers.EVERY_CASE_TAC >>
  gvs[LET_THM,transfer_assign_def,transfer_add_def,transfer_sub_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  rename1 `vi_lookup info op = VarInfo (SOME (Var b)) _` >>
  Cases_on `op` >> gvs[vi_lookup_def] >> metis_tac[]
QED

Triviality m2v_af_self_base_zero:
  wf_function fn /\ wf_ssa fn /\
  ALOOKUP (af_compute_fn_var_info fn) v = SOME (VarInfo (SOME (Var v)) d) ==> d = 0w
Proof
  strip_tac >> CCONTR_TAC >> drule_all m2v_af_info_at_output >> strip_tac >>
  `?u e. MEM (Var u) i.inst_operands /\ MEM i.inst_opcode [ADD;SUB;ASSIGN] /\
    vi_lookup (FOLDL af_compute_info_step [] pre) (Var u) = VarInfo (SOME (Var v)) e` by
    (irule m2v_af_info_nondefault_source >> qexistsl_tac [`d`,`v`] >> simp[]) >>
  `MEM i (fn_insts fn)` by simp[] >>
  drule fn_insts_mem_block >> strip_tac >>
  `ssa_form fn /\ def_dominates_uses fn` by fs[wf_ssa_def] >>
  `i.inst_opcode <> PHI` by fs[] >>
  `def_available_at fn bb (SOME i) u` by metis_tac[def_dominates_uses_def] >>
  `u <> v` by metis_tac[ssa_output_unavailable_at_definition,MEM] >>
  `ALOOKUP (FOLDL af_compute_info_step [] pre) u = SOME (VarInfo (SOME (Var v)) e)` by
    (Cases_on `ALOOKUP (FOLDL af_compute_info_step [] pre) u` >> fs[vi_lookup_def]) >>
  `ALOOKUP (af_compute_fn_var_info fn) u = SOME (VarInfo (SOME (Var v)) e)` by
    metis_tac[m2v_af_prefix_lookup] >>
  qpat_x_assum `def_available_at fn bb (SOME i) u`
    (strip_assume_tac o REWRITE_RULE [def_available_at_def]) >>
  rename1 `MEM ui ub.bb_instructions` >>
  rename1 `fn_dominates fn ub.bb_label bb.bb_label` >>
  `def_available_at fn ub (SOME ui) v` by
    (mp_tac (Q.INST [`fn` |-> `fn`,`bb` |-> `ub`,`inst` |-> `ui`,
       `v` |-> `u`,`vi` |-> `VarInfo (SOME (Var v)) e`,`b` |-> `v`]
       af_var_info_base_available) >> simp[vi_base_def]) >>
  qpat_x_assum `def_available_at fn ub (SOME ui) v`
    (strip_assume_tac o REWRITE_RULE [def_available_at_def]) >>
  rename1 `MEM vi vb.bb_instructions` >>
  `vi = i` by metis_tac[ssa_form_output_unique,MEM] >>
  `vb = bb` by metis_tac[wf_function_instruction_block] >> gvs[] >>
  `ub.bb_label = bb.bb_label` by metis_tac[fn_dominates_antisymmetric] >>
  `ub = bb` by
    (irule (Q.INST_TYPE [`:'b` |-> `:string`] distinct_projection_member_eq) >>
     qexistsl_tac [`(\b. [b.bb_label])`,`bb.bb_label`,`fn.fn_blocks`] >>
     fs[wf_function_def,fn_labels_def] >>
     `!bs. FLAT (MAP (\b. [b.bb_label]) bs) = MAP (\b. b.bb_label) bs` by (Induct >> simp[]) >> simp[]) >> gvs[] >>
  `i'' = j` by (irule inst_ids_el_eq >> fs[wf_function_def] >> metis_tac[arithmeticTheory.LESS_TRANS]) >>
  `j' = i'` by (irule inst_ids_el_eq >> fs[wf_function_def] >> metis_tac[arithmeticTheory.LESS_TRANS]) >> decide_tac
QED

Theorem m2v_af_dfg_single_output:
  fn_inst_wf fn /\ dfg_get_def (dfg_build_function fn) v = SOME i /\
  (i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD) ==>
  MEM i (fn_insts fn) /\ i.inst_outputs = [v]
Proof
  strip_tac >> drule dfg_build_function_correct >> strip_tac >> simp[] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  `LENGTH i.inst_outputs = 1` by gvs[inst_wf_def] >>
  Cases_on `i.inst_outputs` >> gvs[]
QED

Triviality m2v_af_prefix_relative:
  wf_function fn /\ wf_ssa fn /\ fn_insts fn = pre ++ tail /\
  vi_lookup (FOLDL af_compute_info_step [] pre) (Var u) = VarInfo (SOME b) e ==>
  (Var u = b /\ e = 0w \/ Var u <> b /\
   ALOOKUP (af_compute_fn_var_info fn) u = SOME (VarInfo (SOME b) e))
Proof
  strip_tac >> Cases_on `ALOOKUP (FOLDL af_compute_info_step [] pre) u` >>
  gvs[vi_lookup_def] >>
  `ALOOKUP (af_compute_fn_var_info fn) u = SOME (VarInfo (SOME b) e)`
    by metis_tac[m2v_af_prefix_lookup] >>
  Cases_on `b = Var u` >> gvs[] >> metis_tac[m2v_af_self_base_zero]
QED

Triviality m2v_af_lookup_lit:
  vi_lookup info (Lit c) = VarInfo NONE c
Proof
  simp[vi_lookup_def]
QED

Triviality m2v_af_literal_info_step:
  wf_function fn /\ wf_ssa fn /\ MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
  (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\ delta = 0w \/
   i.inst_opcode = ADD /\
     (i.inst_operands = [Var u; Lit delta] \/ i.inst_operands = [Lit delta; Var u]) \/
   i.inst_opcode = SUB /\ ?c. i.inst_operands = [Var u; Lit c] /\ delta = -c) /\
  ALOOKUP (af_compute_fn_var_info fn) v = SOME (VarInfo (SOME b) d) ==>
  ?e. (Var u = b /\ e = 0w \/ Var u <> b /\
       ALOOKUP (af_compute_fn_var_info fn) u = SOME (VarInfo (SOME b) e)) /\
      d = e + delta
Proof
  strip_tac >>
  `?pre tail. fn_insts fn = pre ++ i::tail` by metis_tac[MEM_SPLIT] >>
  `ALOOKUP (af_compute_info_step (FOLDL af_compute_info_step [] pre) i) v =
    SOME (VarInfo (SOME b) d)` by metis_tac[af_info_at_definition,MEM] >>
  Cases_on `vi_lookup (FOLDL af_compute_info_step [] pre) (Var u)` >>
  gvs[af_compute_info_step_def,transfer_assign_def,transfer_add_def,
      transfer_sub_def,m2v_af_lookup_lit,wordsTheory.WORD_SUB,AllCaseEqs()] >>
  rename1 `vi_lookup _ (Var u) = VarInfo (SOME b) e0` >>
  `Var u = b /\ e0 = 0w \/ Var u <> b /\
   ALOOKUP (af_compute_fn_var_info fn) u = SOME (VarInfo (SOME b) e0)`
    by (irule m2v_af_prefix_relative >> simp[] >> qexistsl_tac [`pre`,`i::tail`] >> simp[]) >>
  gvs[wordsTheory.word_sub_def,wordsTheory.WORD_ADD_COMM,wordsTheory.WORD_ADD_0]
QED

Triviality m2v_af_literal_addr_step:
  MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
  (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\ delta = 0w \/
   i.inst_opcode = ADD /\
     (i.inst_operands = [Var u; Lit delta] \/ i.inst_operands = [Lit delta; Var u]) \/
   i.inst_opcode = SUB /\ ?c. i.inst_operands = [Var u; Lit c] /\ delta = -c) /\
  m2v_addr_at 3 fn ao u off ==> m2v_addr_at 3 fn ao v (off + delta)
Proof
  strip_tac >> gvs[GSYM wordsTheory.word_sub_def,wordsTheory.WORD_ADD_0]
  >- (irule (cj 2 m2v_addr_at_rules) >> metis_tac[])
  >- (irule (cj 4 m2v_addr_at_rules) >> simp[] >> metis_tac[])
  >- (irule (cj 4 m2v_addr_at_rules) >> simp[] >> metis_tac[]) >>
  irule (cj 5 m2v_addr_at_rules) >> simp[] >> metis_tac[]
QED

Triviality m2v_af_extract_literal:
  (i.inst_opcode = ADD /\ af_extract_val_lit i = SOME (Var u,lit) \/
   i.inst_opcode = SUB /\ af_extract_sub_val_lit i = SOME (Var u,lit)) ==>
  ?c. lit = Lit c /\
      (i.inst_opcode = ADD /\
         (i.inst_operands = [Var u; Lit c] \/ i.inst_operands = [Lit c; Var u]) \/
       i.inst_opcode = SUB /\ i.inst_operands = [Var u; Lit c])
Proof
  rpt strip_tac >> gvs[af_extract_val_lit_def,af_extract_sub_val_lit_def,AllCaseEqs()] >>
  Cases_on `lit` >> gvs[passSharedDefsTheory.is_lit_op_def]
QED

Triviality m2v_af_effective_var:
  af_effective_base dfg seen cur target = Var v ==> ?u. cur = Var u
Proof
  Cases_on `cur` >> ONCE_REWRITE_TAC[af_effective_base_def] >>
  gvs[AllCaseEqs()] >> strip_tac >> gvs[]
QED

Triviality m2v_af_effective_var_cases:
  af_effective_base dfg seen (Var u) target = Var w ==>
  u = w \/ ?prod src. Var u <> target /\
    ~(LENGTH (dfg_get_uses dfg u) > 1) /\ dfg_get_def dfg u = SOME prod /\
    prod.inst_id NOTIN seen /\
    (prod.inst_opcode = ASSIGN /\ prod.inst_operands = [src] \/
     prod.inst_opcode = ADD /\ ?lit. af_extract_val_lit prod = SOME (src,lit)) /\
    af_effective_base dfg (prod.inst_id INSERT seen) src target = Var w
Proof
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [af_effective_base_def])) >> simp[] >>
  Cases_on `Var u = target` >> simp[]
  >- (strip_tac >> gvs[]) >>
  Cases_on `LENGTH (dfg_get_uses dfg u) > 1` >> simp[] >>
  Cases_on `dfg_get_def dfg u` >> simp[] >>
  rename1 `dfg_get_def _ _ = SOME prod` >>
  Cases_on `prod.inst_id IN seen` >> simp[] >>
  Cases_on `prod.inst_opcode = ASSIGN` >> simp[]
  >- (Cases_on `prod.inst_operands` >> simp[] >>
      Cases_on `t` >> simp[] >> metis_tac[]) >>
  Cases_on `prod.inst_opcode = ADD` >> simp[] >>
  Cases_on `af_extract_val_lit prod` >> simp[] >>
  Cases_on `x` >> simp[] >> metis_tac[]
QED

Triviality m2v_af_walk_exact:
  !dfg seen cur target.
    dfg = dfg_build_function gn /\ fn_inst_wf gn /\
    (!x y z delta. MEM x (fn_insts gn) /\ x.inst_outputs = [y] /\
     (x.inst_opcode = ASSIGN /\ x.inst_operands = [Var z] /\ delta = 0w \/
      x.inst_opcode = ADD /\
        (x.inst_operands = [Var z; Lit delta] \/ x.inst_operands = [Lit delta; Var z])) ==>
     (!b d. ALOOKUP (af_compute_fn_var_info fn) y = SOME (VarInfo (SOME b) d) ==>
        ?e. (Var z = b /\ e = 0w \/ Var z <> b /\
             ALOOKUP (af_compute_fn_var_info fn) z = SOME (VarInfo (SOME b) e)) /\
            d = e + delta) /\
     (!ao off. m2v_addr_at 3 fn ao z off ==> m2v_addr_at 3 fn ao y (off + delta))) ==>
    !u w d e x ao. cur = Var u /\ af_effective_base dfg seen cur target = Var w /\
      (Var u = target /\ d = 0w \/ Var u <> target /\
       ALOOKUP (af_compute_fn_var_info fn) u = SOME (VarInfo (SOME target) d)) /\
      (Var w = target /\ e = 0w \/ Var w <> target /\
       ALOOKUP (af_compute_fn_var_info fn) w = SOME (VarInfo (SOME target) e)) /\
      m2v_addr_at 3 fn ao w (x + e) ==>
      m2v_addr_at 3 fn ao u (x + d)
Proof
  ho_match_mp_tac af_effective_base_ind >> rpt gen_tac >> strip_tac >>
  strip_tac >> qpat_x_assum `dfg = _` SUBST_ALL_TAC >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `cur = _` SUBST_ALL_TAC >>
  drule m2v_af_effective_var_cases >> strip_tac
  >- (rpt (qpat_x_assum `!a b c d. _` kall_tac) >> gvs[]) >>
  rename1 `dfg_get_def (dfg_build_function gn) dst = SOME prod` >>
  `MEM prod (fn_insts gn) /\ prod.inst_outputs = [dst]`
    by (irule m2v_af_dfg_single_output >> simp[]) >>
  qpat_assum `af_effective_base _ (_ INSERT _) _ _ = _`
    (strip_assume_tac o MATCH_MP m2v_af_effective_var) >>
  rename1 `src = Var srcv` >> qpat_x_assum `src = _` SUBST_ALL_TAC >>
  `ALOOKUP (af_compute_fn_var_info fn) dst = SOME (VarInfo (SOME target) d)`
    by fs[] >>
  `?delta. (prod.inst_opcode = ASSIGN /\ prod.inst_operands = [Var srcv] /\ delta = 0w \/
      prod.inst_opcode = ADD /\
      (prod.inst_operands = [Var srcv;Lit delta] \/ prod.inst_operands = [Lit delta;Var srcv]))`
    by (Cases_on `prod.inst_opcode = ASSIGN` >- (qexists_tac `0w` >> fs[]) >>
        mp_tac (Q.INST [`i` |-> `prod`,`u` |-> `srcv`,`lit` |-> `lit`]
          m2v_af_extract_literal) >> simp[] >> metis_tac[]) >>
  `(!b d. ALOOKUP (af_compute_fn_var_info fn) dst = SOME (VarInfo (SOME b) d) ==>
     ?e. (Var srcv = b /\ e = 0w \/ Var srcv <> b /\
          ALOOKUP (af_compute_fn_var_info fn) srcv = SOME (VarInfo (SOME b) e)) /\
         d = e + delta) /\
   (!ao off. m2v_addr_at 3 fn ao srcv off ==> m2v_addr_at 3 fn ao dst (off + delta))` by
    (qpat_assum `!x y z delta. MEM x (fn_insts gn) /\ _ ==> _`
       (match_mp_tac o Q.SPECL [`prod`, `dst`, `srcv`, `delta`]) >> asm_rewrite_tac[]) >>
  qpat_x_assum `!b d. ALOOKUP (af_compute_fn_var_info fn) dst = _ ==> _`
    (fn th => qpat_assum
      `ALOOKUP (af_compute_fn_var_info fn) dst = SOME (VarInfo (SOME target) d)`
      (qx_choose_then `d0` (CONJUNCTS_THEN assume_tac) o
       MATCH_MP (Q.SPECL [`target`, `d`] th))) >>
  rename1 `d = d0 + delta` >>
  `m2v_addr_at 3 fn ao srcv (x + d0)` by
    ((Cases_on `prod.inst_opcode = ASSIGN` >|
       [qpat_x_assum `!a b c ds. _ ==> _`
          (qspecl_then [`dst`,`prod`,`Var srcv`,`[]`] mp_tac),
        qpat_x_assum `!a b c ds e. _ ==> _`
          (qspecl_then [`dst`,`prod`,`(Var srcv,lit)`,`Var srcv`,`lit`] mp_tac)]) >>
     (impl_tac >- (simp[] >> fs[])) >>
     (impl_tac >- asm_rewrite_tac[]) >>
     disch_then (qspecl_then [`srcv`,`w`,`d0`,`e`,`x`,`ao`] mp_tac) >>
     (impl_tac >- asm_rewrite_tac[]) >> rewrite_tac[]) >>
  `m2v_addr_at 3 fn ao dst ((x + d0) + delta)` by
    (qpat_assum `!ao off. m2v_addr_at 3 fn ao srcv off ==> m2v_addr_at 3 fn ao dst _`
      (fn th => qpat_assum `m2v_addr_at 3 fn ao srcv (x + d0)`
        (ACCEPT_TAC o MATCH_MP (Q.SPECL [`ao`, `x + d0`] th)))) >>
  rpt (qpat_x_assum `!a b c d. _` kall_tac) >>
  rpt (qpat_x_assum `!a b c d e. _` kall_tac) >>
  gvs[wordsTheory.WORD_ADD_ASSOC,wordsTheory.WORD_ADD_0]
QED

Triviality m2v_af_rewrite_delta:
  af_rewrite_inst dfg info i = SOME r /\ r.inst_outputs = [v] /\
  (r.inst_opcode = ASSIGN /\ r.inst_operands = [Var u] /\ delta = 0w \/
   r.inst_opcode = ADD /\
     (r.inst_operands = [Var u;Lit delta] \/ r.inst_operands = [Lit delta;Var u])) ==>
  ?b d e imm lit. i.inst_outputs = [v] /\
    ALOOKUP info v = SOME (VarInfo (SOME b) d) /\
    (i.inst_opcode = ADD /\ af_extract_val_lit i = SOME (imm,lit) \/
     i.inst_opcode = SUB /\ af_extract_sub_val_lit i = SOME (imm,lit)) /\
    af_effective_base dfg {} imm b = Var u /\
    (Var u = b /\ e = 0w \/ Var u <> b /\ ALOOKUP info u = SOME (VarInfo (SOME b) e)) /\
    d = e + delta
Proof
  simp[af_rewrite_inst_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  Cases_on `vi` >> gvs[vi_base_def,vi_offset_def] >>
  TRY (Cases_on `evi`) >> gvs[vi_base_def,vi_offset_def] >>
  metis_tac[wordsTheory.WORD_SUB_ADD,wordsTheory.WORD_ADD_COMM,wordsTheory.WORD_ADD_0]
QED

Theorem m2v_af_changed:
  af_transform_inst dfg info i = r /\ r <> i ==>
  af_rewrite_inst dfg info i = SOME r
Proof
  Cases_on `af_rewrite_inst dfg info i` >> simp[af_transform_inst_def, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality m2v_af_rewrite_exact:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ MEM i (fn_insts fn) /\ fn_inst_wf gn /\
  (!x y z delta. MEM x (fn_insts gn) /\ x.inst_outputs = [y] /\
     (x.inst_opcode = ASSIGN /\ x.inst_operands = [Var z] /\ delta = 0w \/
      x.inst_opcode = ADD /\
        (x.inst_operands = [Var z; Lit delta] \/ x.inst_operands = [Lit delta; Var z])) ==>
     (!b d. ALOOKUP (af_compute_fn_var_info fn) y = SOME (VarInfo (SOME b) d) ==>
        ?e. (Var z = b /\ e = 0w \/ Var z <> b /\
             ALOOKUP (af_compute_fn_var_info fn) z = SOME (VarInfo (SOME b) e)) /\
            d = e + delta) /\
     (!ao off. m2v_addr_at 3 fn ao z off ==> m2v_addr_at 3 fn ao y (off + delta))) /\
  af_rewrite_inst (dfg_build_function gn) (af_compute_fn_var_info fn) i = SOME r /\
  r.inst_outputs = [v] /\
  (r.inst_opcode = ASSIGN /\ r.inst_operands = [Var u] /\ delta = 0w \/
   r.inst_opcode = ADD /\
     (r.inst_operands = [Var u;Lit delta] \/ r.inst_operands = [Lit delta;Var u])) /\
  m2v_addr_at 3 fn ao u off ==> m2v_addr_at 3 fn ao v (off + delta)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_af_rewrite_delta >>
  disch_then (qx_choosel_then [`b`,`d`,`e`,`imm`,`lit`] (map_every assume_tac o CONJUNCTS)) >>
  drule m2v_af_effective_var >> disch_then (qx_choose_then `srcv` SUBST_ALL_TAC) >>
  `?c. (i.inst_opcode = ADD /\
        (i.inst_operands = [Var srcv;Lit c] \/ i.inst_operands = [Lit c;Var srcv]) \/
       i.inst_opcode = SUB /\ ?w. i.inst_operands = [Var srcv;Lit w] /\ c = -w)`
    by (mp_tac (Q.INST [`u` |-> `srcv`] m2v_af_extract_literal) >>
        impl_tac >- metis_tac[] >> metis_tac[]) >>
  `?d0. (Var srcv = b /\ d0 = 0w \/ Var srcv <> b /\
    ALOOKUP (af_compute_fn_var_info fn) srcv = SOME (VarInfo (SOME b) d0)) /\ d = d0 + c` by
    (mp_tac (Q.INST [`u` |-> `srcv`,`delta` |-> `c`] m2v_af_literal_info_step) >> simp[]) >>
  `m2v_addr_at 3 fn ao u ((off - e) + e)` by simp[wordsTheory.WORD_SUB_ADD] >>
  `m2v_addr_at 3 fn ao srcv ((off - e) + d0)` by
    (mp_tac (Q.SPECL [`dfg_build_function gn`,`{}`,`Var srcv`,`b`] m2v_af_walk_exact) >>
     (impl_tac >- asm_rewrite_tac[]) >>
     disch_then (qspecl_then [`srcv`,`u`,`d0`,`e`,`off-e`,`ao`] mp_tac) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `!x y z delta. MEM x (fn_insts gn) /\ _ ==> _` kall_tac >>
  `m2v_addr_at 3 fn ao v (((off-e)+d0)+c)` by
    (irule m2v_af_literal_addr_step >> qexistsl_tac [`i`,`srcv`] >> simp[]) >>
  `((off-e)+d0)+c = off+delta` by
    (`d0+c = e+delta` by metis_tac[] >>
     REWRITE_TAC[GSYM wordsTheory.WORD_ADD_ASSOC] >>
     qpat_x_assum `d0+c = _` SUBST1_TAC >>
     REWRITE_TAC[wordsTheory.WORD_ADD_ASSOC,wordsTheory.WORD_SUB_ADD]) >>
  metis_tac[]
QED

Triviality m2v_af_transform_literal:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  MEM r (fn_insts (af_transform_function fn)) /\ r.inst_outputs = [v] /\
  (r.inst_opcode = ASSIGN /\ r.inst_operands = [Var u] /\ delta = 0w \/
   r.inst_opcode = ADD /\
     (r.inst_operands = [Var u;Lit delta] \/ r.inst_operands = [Lit delta;Var u]) \/
   r.inst_opcode = SUB /\ ?c. r.inst_operands = [Var u;Lit c] /\ delta = -c) /\
  m2v_addr_at 3 fn ao u off ==> m2v_addr_at 3 fn ao v (off + delta)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `literal_shape = \i u delta.
    i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\ delta = 0w \/
    i.inst_opcode = ADD /\
      (i.inst_operands = [Var u; Lit delta] \/ i.inst_operands = [Lit delta; Var u]) \/
    i.inst_opcode = SUB /\ ?c. i.inst_operands = [Var u; Lit c] /\ delta = -c` >>
  qabbrev_tac `info = af_compute_fn_var_info fn` >>
  qabbrev_tac `slot_ok = \i. inst_wf i /\
    !v u delta. i.inst_outputs = [v] /\ literal_shape i u delta ==>
      (!b d. ALOOKUP info v = SOME (VarInfo (SOME b) d) ==>
        ?e. (Var u = b /\ e = 0w \/ Var u <> b /\
          ALOOKUP info u = SOME (VarInfo (SOME b) e)) /\ d = e + delta) /\
      (!ao off. m2v_addr_at 3 fn ao u off ==> m2v_addr_at 3 fn ao v (off + delta))` >>
  `!i. MEM i (fn_insts fn) ==> slot_ok i` by
    (simp[Abbr `slot_ok`, Abbr `literal_shape`, Abbr `info`] >>
     gen_tac >> disch_tac >> conj_tac
     >- metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
     qx_genl_tac [`out`, `src`, `offset`] >>
     disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
     >- (rpt gen_tac >> disch_tac >>
         match_mp_tac (Q.INST [`i` |-> `i`, `v` |-> `out`] m2v_af_literal_info_step) >>
         asm_rewrite_tac[]) >>
     rpt gen_tac >> disch_tac >>
     match_mp_tac (Q.INST [`i` |-> `i`, `u` |-> `src`] m2v_af_literal_addr_step) >>
     asm_rewrite_tac[]) >>
  `EVERY slot_ok (fn_insts (af_transform_function fn))` by
    (match_mp_tac (BETA_RULE (Q.SPECL [`\g. EVERY slot_ok (fn_insts g)`, `fn`]
       af_transform_function_preserves)) >>
     conj_tac >- simp[EVERY_MEM] >>
     qx_genl_tac [`cur`, `b`, `k`] >> strip_tac >>
     qabbrev_tac `bb = EL b cur.fn_blocks` >>
     qabbrev_tac `old = EL k (EL b fn.fn_blocks).bb_instructions` >>
     qabbrev_tac `next = af_transform_inst (dfg_build_function cur) info old` >>
     qabbrev_tac `bb' = bb with bb_instructions := LUPDATE next k bb.bb_instructions` >>
     qabbrev_tac `gn = cur with fn_blocks := LUPDATE bb' b cur.fn_blocks` >>
     `MEM bb cur.fn_blocks` by
       (qpat_assum `MAP _ cur.fn_blocks = _` (mp_tac o Q.AP_TERM `LENGTH`) >>
        simp[Abbr `bb`] >> metis_tac[EL_MEM]) >>
     `EVERY slot_ok (fn_insts gn)` suffices_by
       simp[Abbr `gn`, Abbr `bb'`, Abbr `next`, Abbr `bb`, Abbr `old`, Abbr `info`] >>
     simp[EVERY_MEM] >>
     qx_gen_tac `i` >> disch_tac >>
     `MEM i (fn_insts cur) \/ i = next` by
       (qpat_x_assum `MEM i (fn_insts _)` mp_tac >> simp[Abbr `gn`] >>
        disch_then (qx_choose_then `blk` (strip_assume_tac o
          REWRITE_RULE [ir_function_accfupds, combinTheory.K_THM]) o
          MATCH_MP fn_insts_mem_block) >>
        drule MEM_LUPDATE_E >> strip_tac
        >- (gvs[Abbr `bb'`] >> drule MEM_LUPDATE_E >> strip_tac >>
            metis_tac[MEM_fn_insts]) >>
        metis_tac[MEM_fn_insts])
     >- metis_tac[EVERY_MEM] >>
     `MEM old (fn_insts fn)` by
       (simp[Abbr `old`] >> irule MEM_fn_insts >>
        qexists_tac `EL b fn.fn_blocks` >> simp[EL_MEM]) >>
     Cases_on `next = old` >- metis_tac[] >>
     `af_rewrite_inst (dfg_build_function cur) info old = SOME next` by
       (irule m2v_af_changed >> simp[Abbr `next`]) >>
     qpat_x_assum `i = next` SUBST_ALL_TAC >>
     `next.inst_opcode <> SUB` by
       (drule af_rewrite_inst_cases >> rpt strip_tac >> fs[]) >>
     qpat_assum `Abbrev (slot_ok = _)`
       (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >> BETA_TAC >> conj_tac
     >- (drule af_rewrite_inst_cases >> rpt strip_tac >> simp[inst_wf_def]) >>
     qx_genl_tac [`out`, `src`, `offset`] >>
     DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
     mp_tac (Q.INST [`dfg` |-> `dfg_build_function cur`, `i` |-> `old`,
       `r` |-> `next`, `v` |-> `out`, `u` |-> `src`, `delta` |-> `offset`]
       m2v_af_rewrite_delta) >>
     (impl_tac >- (qpat_x_assum `literal_shape next src offset` mp_tac >>
       simp[Abbr `literal_shape`])) >>
     disch_then (qx_choosel_then [`base_op`, `dd`, `ee`, `imm`, `literal`]
       (map_every assume_tac o CONJUNCTS)) >>
     conj_tac >- (rpt strip_tac >> gvs[]) >>
     rpt gen_tac >> disch_tac >>
     match_mp_tac (Q.INST [`gn` |-> `cur`, `i` |-> `old`, `r` |-> `next`,
       `u` |-> `src`] m2v_af_rewrite_exact) >>
     qpat_assum `Abbrev (info = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_x_assum `EVERY slot_ok (fn_insts cur)` mp_tac >>
     simp[EVERY_MEM, Abbr `slot_ok`] >> disch_tac >> rpt conj_tac
     >- (simp[fn_inst_wf_def] >> metis_tac[MEM_fn_insts])
     >- (qx_genl_tac [`src_inst`, `dst`, `src_var`, `step_delta`] >>
         disch_then (map_every assume_tac o CONJUNCTS) >>
         qpat_assum `!i. MEM i (fn_insts cur) ==> _`
           (fn th => qpat_assum `MEM src_inst (fn_insts cur)`
             (qspecl_then [`dst`, `src_var`, `step_delta`] mp_tac o
              CONJUNCT2 o MATCH_MP (Q.SPEC `src_inst` th))) >>
         (impl_tac >- (qpat_assum `src_inst.inst_opcode = ASSIGN /\ _ \/ _`
             DISJ_CASES_TAC >> simp[Abbr `literal_shape`])) >> rewrite_tac[]) >>
     qpat_x_assum `literal_shape next src offset` mp_tac >> simp[Abbr `literal_shape`]) >>
  qpat_x_assum `EVERY slot_ok _` (mp_tac o REWRITE_RULE[EVERY_MEM]) >>
  disch_then (qspec_then `r` mp_tac) >> asm_rewrite_tac[] >>
  simp[Abbr `slot_ok`, Abbr `literal_shape`] >> metis_tac[]
QED

Theorem m2v_addr_at_affine_folding_back:
  !fn ao v off.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_addr_at 4 (af_transform_function fn) ao v off ==>
    m2v_addr_at 3 fn ao v off
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `m2v_addr_at 4 _ _ _ _` mp_tac >>
  qid_spec_tac `off` >> qid_spec_tac `v` >>
  ho_match_mp_tac m2v_addr_at_ind >> rpt conj_tac >> rpt strip_tac
  >- simp[m2v_addr_at_rules]
  >- (rename1 `i.inst_outputs = [dst]` >>
      mp_tac (Q.INST [`delta` |-> `0w:bytes32`,`r` |-> `i`,`u` |-> `v`,`v` |-> `dst`]
        m2v_af_transform_literal) >> simp[wordsTheory.WORD_ADD_0])
  >- (irule (cj 3 m2v_addr_at_rules) >> qexistsl_tac [`i`,`v`] >> fs[m2v_af_mem_fixed])
  >- (irule m2v_af_transform_literal >> simp[] >> qexistsl_tac [`i`,`v`] >> simp[])
  >- (irule m2v_af_transform_literal >> simp[] >> qexistsl_tac [`i`,`v`] >> simp[])
  >- (simp[wordsTheory.word_sub_def] >>
      irule m2v_af_transform_literal >> metis_tac[]) >>
  `i.inst_opcode <> ASSIGN` by (strip_tac >> fs[sccpDefsTheory.is_sccp_foldable_def]) >>
  `MEM i (fn_insts fn)` by fs[m2v_af_mem_fixed] >>
  irule (cj 6 m2v_addr_at_rules) >> simp[] >> qexistsl_tac [`i`,`off`,`v`] >> simp[]
QED

Theorem m2v_return_size_line_affine_folding_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_return_size_line 3 fn ==>
    m2v_return_size_line 4 (af_transform_function fn)
Proof
  gen_tac >> strip_tac >>
  qpat_x_assum `m2v_return_size_line 3 fn` mp_tac >>
  REWRITE_TAC[m2v_return_size_line_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `MEM a (fn_insts fn)` by
    (mp_tac (Q.INST [`i` |-> `a`,`fn` |-> `fn`] m2v_af_mem_fixed) >> simp[]) >>
  `MEM inst (fn_insts fn)` by
    (mp_tac (Q.INST [`i` |-> `inst`,`fn` |-> `fn`] m2v_af_mem_fixed) >> simp[]) >>
  `m2v_addr_at 3 fn ao v 0w` by metis_tac[m2v_addr_at_affine_folding_back] >>
  qpat_assum `!a ao inst v rest. _ ==> _`
    (qspecl_then [`a`,`ao`,`inst`,`v`,`rest`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC
QED

(* ----- 6. Bridge, ADD case --------------------------------------------- *)

(* At row 8 a literal-32 allocation that Mem2Var promotes has no ADD with
   an operand in W, whatever the other operand.  This is the case the
   bridge m2v_store_line_promotable_wf_paths gains. *)
Theorem m2v_promotable_no_add_witness:
  !fn a ao i m x.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
    a.inst_outputs = [ao] /\ a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_can_promote_alloca ao (dfg_get_uses (dfg_build_function fn) ao) /\
    m2v_write_member 8 fn ao m /\
    MEM i (fn_insts fn) /\ i.inst_opcode = ADD /\
    (i.inst_operands = [Var m; x] \/ i.inst_operands = [x; Var m]) ==>
    F
Proof
  rpt gen_tac >> strip_tac >>
  `!j. MEM j (fn_insts fn) /\ MEM (Var ao) j.inst_operands ==>
       j.inst_opcode <> ASSIGN /\ j.inst_opcode <> ADD` by
    (rpt strip_tac >>
     `MEM j (dfg_get_uses (dfg_build_function fn) ao)` by
       metis_tac[mem_var_operand_vars, dfg_build_function_uses_complete] >>
     gvs[m2v_can_promote_alloca_def, EVERY_MEM, m2v_is_pointer_use_def] >>
     qpat_x_assum `!e. MEM e (dfg_get_uses _ _) ==> _`
       (qspec_then `j` mp_tac) >> simp[]) >>
  `!v. m2v_write_member 8 fn ao v ==> v = ao` by
    (ho_match_mp_tac m2v_write_member_ind >>
     simp[] >> rpt strip_tac >> gvs[] >> metis_tac[MEM]) >>
  gvs[] >> metis_tac[MEM]
QED

(* ----- 7. The weakened witness across 6 -> 7 and 7 -> 8 ---------------- *)

(* From row 6 on the witness does not read the path. *)
(* A merge preserves every ordinary defining instruction. *)
Theorem m2v_scfg_merge_retains_def[local]:
  wf_function f /\ fn_inst_wf f /\ ssa_form f /\
  MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ can_merge_blocks f a b /\
  MEM i (fn_insts f) /\ i.inst_opcode <> PHI /\ MEM v i.inst_outputs /\
  g = (f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b))) ==>
  MEM i (fn_insts g)
Proof
  strip_tac >>
  `!j. MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> j = i` by
    metis_tac[ssa_form_output_unique, fn_insts_mem_block] >>
  `EVERY (\bb. EVERY (\j. MEM v j.inst_outputs ==> j = i) bb.bb_instructions)
         g.fn_blocks` by
    (gvs[] >> irule chain_merge_every_inst >>
     simp[EVERY_MEM, subst_label_inst_def] >>
     metis_tac[MEM_fn_insts]) >>
  qpat_x_assum `MEM i (fn_insts f)` (strip_assume_tac o MATCH_MP fn_insts_mem_block) >>
  drule_all chain_merge_output_witness >> strip_tac >>
  `inst' = i` by (gvs[EVERY_MEM] >> metis_tac[]) >>
  irule MEM_fn_insts >> simp[] >> metis_tac[]
QED

Theorem m2v_scfg_bypass_retains_def[local]:
  wf_function f /\ fn_inst_wf f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  MEM i (fn_insts f) /\ i.inst_opcode <> PHI /\ MEM v i.inst_outputs ==>
  MEM i (fn_insts g)
Proof
  strip_tac >>
  drule_all fn_insts_mem_block >> strip_tac >>
  `~is_terminator i.inst_opcode` by
    metis_tac[fn_inst_wf_def, terminator_no_outputs, MEM] >>
  `bb.bb_label <> b.bb_label` by
    (strip_tac >> `bb = b` by
       metis_tac[lookup_block_member_label, wf_function_def, same_label_same_block] >>
     gvs[] >> imp_res_tac lookup_block_member_label >>
     metis_tac[bypassed_block_no_outputs, MEM]) >>
  drule_all do_merge_jump_output_block >> strip_tac >>
  drule_all do_merge_jump_block_map >>
  disch_then (qx_choose_then `src` (qx_choose_then `target` strip_assume_tac)) >>
  `src = bb` by metis_tac[same_label_same_block] >>
  gvs[] >>
  irule MEM_fn_insts >> goal_assum (drule_at Any) >>
  simp[MEM_MAP] >>
  qexists `i` >> simp[] >> rpt IF_CASES_TAC >> gvs[update_phi_bypass_non_phi]
QED

Theorem m2v_scfg_fix_retains_nonphi[local]:
  MEM i (fn_insts f) /\ i.inst_opcode <> PHI ==>
  MEM i (fn_insts (fix_all_phis f))
Proof
  strip_tac >> drule fn_insts_mem_block >> strip_tac >>
  irule MEM_fn_insts >>
  qexists `fix_phis_in_block (pred_labels f bb.bb_label) bb` >>
  conj_tac
  >- (simp[fix_all_phis_def, MEM_MAP] >> qexists `bb` >> simp[]) >>
  simp[fix_phis_in_block_def, MEM_FILTER, MEM_MAP] >>
  qexists `i` >> simp[fix_phi_inst_non_phi]
QED

Theorem m2v_scfg_round_retains_def[local]:
  scfg_reachuses_inv f /\ ssa_form f /\
  MEM bb f.fn_blocks /\ fn_reachable f bb.bb_label /\
  MEM i bb.bb_instructions /\ i.inst_opcode <> PHI /\ MEM v i.inst_outputs ==>
  ?out. MEM out (FST (simplify_cfg_round_with_labels f)).fn_blocks /\
        fn_reachable (FST (simplify_cfg_round_with_labels f)) out.bb_label /\
        MEM i out.bb_instructions
Proof
  strip_tac >>
  Cases_on `fn_entry_label f`
  >- (fs[fn_reachable_def]) >>
  qabbrev_tac `start = fix_all_phis (remove_unreachable_blocks f)` >>
  `wf_function f` by fs[scfg_reachuses_inv_def] >>
  `MEM i (fn_insts (remove_unreachable_blocks f))` by
    metis_tac[remove_unreachable_blocks_member, MEM_fn_insts] >>
  `scfg_collapse_inv start /\ all_reachable start /\ ssa_form start /\
    MEM i (fn_insts start)` by
    (simp[Abbr `start`, repair_reachable_collapse_inv,
          m2v_scfg_fix_retains_nonphi] >>
     metis_tac[remove_unreachable_blocks_wf, remove_unreachable_blocks_reachable,
       remove_unreachable_blocks_ssa, fix_all_phis_all_reachable, fix_all_phis_ssa]) >>
  qabbrev_tac `Q = \g. scfg_collapse_inv g /\ all_reachable g /\
                       ssa_form g /\ MEM i (fn_insts g)` >>
  `!g lm vis lbl. Q g ==> Q (FST (collapse_dfs g lm vis lbl))` by
    (ho_match_mp_tac collapse_dfs_preserves_predicate >>
     simp[Abbr `Q`] >> conj_tac >> rpt strip_tac
     >- metis_tac[do_merge_jump_collapse_inv]
     >- (fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
         metis_tac[do_merge_jump_all_reachable_jnz])
     >- (fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
         metis_tac[do_merge_jump_ssa])
     >- (fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
         metis_tac[m2v_scfg_bypass_retains_def])
     >- metis_tac[chain_merge_collapse_inv, lookup_block_member_label]
     >- (fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
         metis_tac[chain_merge_all_reachable, lookup_block_member_label])
     >- (fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
         metis_tac[chain_merge_ssa, lookup_block_member_label]) >>
     fs[scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
     metis_tac[m2v_scfg_merge_retains_def, lookup_block_member_label]) >>
  Cases_on `collapse_dfs start [] [] x` >> PairCases_on `r` >>
  rename1 `collapse_dfs start [] [] entry = (g,lm,vis)` >>
  `Q g` by
    (first_x_assum (qspecl_then [`start`,`[]`,`[]`,`entry`] mp_tac) >>
     simp[Abbr `Q`]) >>
  `ALL_DISTINCT (fn_labels start)` by
    fs[scfg_collapse_inv_def, scfg_reachuses_inv_def, wf_function_def] >>
  `subst_block_labels_fn lm g = g` by
    (irule subst_block_labels_fn_inactive >>
     fs[Abbr `Q`, scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
     metis_tac[simplifyCfgStructTheory.collapse_dfs_sources_absent]) >>
  `wf_function g /\ all_reachable g /\ MEM i (fn_insts g)` by
    fs[Abbr `Q`, scfg_collapse_inv_def, scfg_reachuses_inv_def] >>
  `MEM i (fn_insts (remove_unreachable_blocks g))` by
    metis_tac[fn_insts_mem_block, remove_unreachable_blocks_member,
              MEM_fn_insts, all_reachable_def] >>
  `fix_all_phis (remove_unreachable_blocks f) = start` by simp[Abbr `start`] >>
  simp[simplify_cfg_round_with_labels_def] >>
  `MEM i (fn_insts (fix_all_phis (remove_unreachable_blocks g)))` by
    metis_tac[m2v_scfg_fix_retains_nonphi] >>
  `all_reachable (fix_all_phis (remove_unreachable_blocks g))` by
    simp[remove_unreachable_blocks_wf, remove_unreachable_blocks_reachable,
         fix_all_phis_all_reachable] >>
  metis_tac[fn_insts_mem_block, all_reachable_def]
QED

Theorem m2v_scfg_iter_retains_def[local]:
  !n f bb i v.
    scfg_reachuses_inv f /\ ssa_form f /\
    MEM bb f.fn_blocks /\ fn_reachable f bb.bb_label /\
    MEM i bb.bb_instructions /\ i.inst_opcode <> PHI /\ MEM v i.inst_outputs ==>
    ?out. MEM out (FST (simplify_cfg_iter_with_labels n f)).fn_blocks /\
          fn_reachable (FST (simplify_cfg_iter_with_labels n f)) out.bb_label /\
          MEM i out.bb_instructions
Proof
  Induct >- (simp[simplify_cfg_iter_with_labels_def] >> metis_tac[]) >>
  rpt strip_tac >>
  drule_all m2v_scfg_round_retains_def >> strip_tac >>
  `scfg_reachuses_inv (FST (simplify_cfg_round_with_labels f))` by
    simp[simplify_cfg_round_reachuses_inv] >>
  `ssa_form (FST (simplify_cfg_round_with_labels f))` by
    (fs[scfg_reachuses_inv_def] >> metis_tac[simplify_cfg_round_ssa, simplify_cfg_round_def]) >>
  Cases_on `simplify_cfg_round_with_labels f` >> gvs[] >>
  simp[simplify_cfg_iter_with_labels_def] >>
  IF_CASES_TAC >- (qexists `bb` >> simp[]) >>
  Cases_on `simplify_cfg_iter_with_labels n q` >> gvs[] >>
  metis_tac[pairTheory.FST]
QED

Theorem m2v_scfg_live_producer[local]:
  wf_function f /\ ssa_form f /\ fn_defs_reach_uses f /\
  MEM bb f.fn_blocks /\ fn_reachable f bb.bb_label /\
  MEM use bb.bb_instructions /\ use.inst_opcode <> PHI /\
  MEM (Var v) use.inst_operands /\ MEM d (fn_insts f) /\
  MEM v d.inst_outputs ==>
  ?db. MEM db f.fn_blocks /\ fn_reachable f db.bb_label /\
       MEM d db.bb_instructions
Proof
  strip_tac >>
  `def_on_all_paths f bb (SOME use) v` by
    (fs[fn_defs_reach_uses_def] >> metis_tac[]) >>
  drule_all fn_insts_mem_block >> strip_tac >>
  drule_all def_on_all_paths_dominating_witness >>
  metis_tac[fn_dominates_dom_reachable]
QED

Theorem m2v_scfg_write_for_live_use[local]:
  wf_function f /\ ssa_form f /\ fn_defs_reach_uses f /\
  ssa_form g /\
  (!bb i v. MEM bb f.fn_blocks /\ fn_reachable f bb.bb_label /\
    MEM i bb.bb_instructions /\ i.inst_opcode <> PHI /\ MEM v i.inst_outputs ==>
    MEM i (fn_insts g)) /\
  MEM a (fn_insts f) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
  !m. m2v_write_member 6 f ao m ==>
    !bb use. MEM bb f.fn_blocks /\ fn_reachable f bb.bb_label /\
      MEM use bb.bb_instructions /\ use.inst_opcode <> PHI /\
      MEM (Var m) use.inst_operands ==> m2v_write_member 7 g ao m
Proof
  strip_tac >>
  `!v i. MEM i (fn_insts g) /\ MEM v i.inst_outputs ==>
     LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts g)) = 1` by
    (rpt strip_tac >>
     `MEM i (FILTER (\d. MEM v d.inst_outputs) (fn_insts g))` by simp[MEM_FILTER] >>
     `LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts g)) <= 1` by
       metis_tac[ssa_outputs_single_def, ssa_form_def] >>
     Cases_on `FILTER (\d. MEM v d.inst_outputs) (fn_insts g)` >> gvs[] >>
     Cases_on `t` >> gvs[]) >>
  ho_match_mp_tac m2v_write_member_ind >> simp[] >> conj_tac >>
  rpt strip_tac
  >- (`MEM ao a.inst_outputs` by simp[] >>
      drule_all m2v_scfg_live_producer >> strip_tac >>
      `a.inst_opcode <> PHI` by simp[] >>
      `MEM a (fn_insts g)` by metis_tac[] >>
      irule (cj 1 m2v_write_member_rules) >> metis_tac[]) >>
  rename1 `i.inst_outputs = [dst]` >> rename1 `i.inst_operands = [Var src]` >>
  `MEM dst i.inst_outputs` by simp[] >>
  drule_all m2v_scfg_live_producer >> strip_tac >>
  `i.inst_opcode <> PHI` by simp[] >>
  `MEM i (fn_insts g)` by metis_tac[] >>
  irule (cj 2 m2v_write_member_rules) >> conj_tac
  >- metis_tac[] >>
  qexistsl [`i`,`src`] >> simp[] >>
  first_x_assum irule >> qexistsl [`db`,`i`] >> simp[]
QED

Theorem m2v_add_witness_simplify_cfg_phi_carry:
  !fn a ao path path'.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    first_block_no_phi fn /\ scfg_jnz_condition_ok fn /\ ssa_weak fn /\
    MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    m2v_add_witness 6 fn ao path NONE ==>
    m2v_add_witness 7 (simplify_cfg_fn fn) ao path' NONE
Proof
  rpt gen_tac >> strip_tac >>
  `scfg_phi_safe fn` by
    (fs[scfg_phi_safe_def, first_block_no_phi_def, ssa_weak_def] >>
     conj_tac >- metis_tac[ssa_form_output_unique] >>
     rpt strip_tac >>
     `fn_cfg_edge fn pred_bb.bb_label bb.bb_label` by
       (simp[fn_cfg_edge_def] >> metis_tac[]) >>
     fs[fn_phis_cover_preds_def] >> metis_tac[phi_pairs_resolve_phi_some]) >>
  `scfg_reachuses_inv fn /\ ssa_form fn` by
    fs[ssa_weak_def, scfg_reachuses_inv_def] >>
  `!bb i v. MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
    MEM i bb.bb_instructions /\ i.inst_opcode <> PHI /\ MEM v i.inst_outputs ==>
    ?out. MEM out (simplify_cfg_fn fn).fn_blocks /\
          fn_reachable (simplify_cfg_fn fn) out.bb_label /\ MEM i out.bb_instructions` by
    (rpt strip_tac >> simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def] >>
     irule m2v_scfg_iter_retains_def >> metis_tac[]) >>
  `ssa_form (simplify_cfg_fn fn)` by
    simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def,
         simplify_cfg_iter_with_labels_ssa] >>
  fs[m2v_add_witness_def] >>
  `LENGTH i.inst_outputs = 1` by
    (`inst_wf i` by metis_tac[fn_inst_wf_def] >> qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
  `?v. MEM v i.inst_outputs` by
    (Cases_on `i.inst_outputs` >> gvs[]) >>
  `i.inst_opcode <> PHI` by simp[] >>
  `?out. MEM out (simplify_cfg_fn fn).fn_blocks /\
         fn_reachable (simplify_cfg_fn fn) out.bb_label /\ MEM i out.bb_instructions` by
    metis_tac[] >>
  `m2v_write_member 7 (simplify_cfg_fn fn) ao m` by
    (irule m2v_scfg_write_for_live_use >>
     conj_tac >- simp[] >>
     qexistsl [`a`,`w_bb`,`fn`,`i`] >>
     fs[ssa_weak_def] >> metis_tac[MEM_fn_insts, MEM]) >>
  qexistsl [`out`,`i`,`x`,`y`,`m`] >> simp[]
QED

(* AssignElimination may replace the W operand m by the end of its copy
   chain; W at row 8 is closed under that by the frozen carries' lemma
   m2v_ae_write_forward (carries, local):
     wf_function fn /\ wf_ssa fn /\ MEM a (fn_insts fn) /\
     a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
     !v. m2v_write_member 7 fn ao v ==>
         ?w. subst_op_map (assign_elim_copies fn) (Var v) = Var w /\
             m2v_write_member 8 (assign_elim_function fn) ao w
   It must be exported (it is [local]) for this carry to cite it. *)
Theorem m2v_add_witness_assign_elim_carry:
  !fn a ao path path'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    assign_elim_pin_label_safe fn /\
    MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    m2v_add_witness 7 fn ao path NONE ==>
    m2v_add_witness 8 (assign_elim_function fn) ao path' NONE
Proof
  rpt gen_tac >> strip_tac >> fs[m2v_add_witness_def] >>
  drule_all m2v_ae_write_forward >> strip_tac >>
  `~is_forwardable_assign (phi_used_vars fn) i` by
    (strip_tac >> drule assign_elim_forwardable_shape >> simp[]) >>
  qabbrev_tac `out = w_bb with bb_instructions :=
    FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn))
              w_bb.bb_instructions)` >>
  `MEM out (assign_elim_function fn).fn_blocks` by
    (simp[pin_block_mem] >> qexists `w_bb` >> simp[Abbr `out`]) >>
  `MEM (subst_operands_map (assign_elim_copies fn) i) out.bb_instructions` by
    (simp[Abbr `out`, pin_list_mem] >> qexists `i` >> simp[]) >>
  `fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn` by
    metis_tac[pin_cfg_edge, assign_elim_pin_label_safe_def] >>
  `fn_reachable (assign_elim_function fn) out.bb_label` by
    fs[Abbr `out`, fn_reachable_def, pin_entry_label] >>
  qexistsl [`out`, `subst_operands_map (assign_elim_copies fn) i`,
            `subst_op_map (assign_elim_copies fn) x`,
            `subst_op_map (assign_elim_copies fn) y`, `w`] >>
  simp[subst_operands_map_def]
QED

(* ===================================================================== *)
(* Pre-walk guard-back: guard ON at a stage's output implies guard ON at  *)
(* its input, for the same ALLOCA in the same-named function.  Statements *)
(* only.  The inliner input -> row 0 transition is the last theorem.      *)
(*                                                                        *)
(* Owed per transition besides the per-pass guard-back: the analysis's    *)
(* verdict at a matched INVOKE slot, mutable at the output, is mutable at *)
(* the input (readonly_mem_analyze of both contexts), and the return-     *)
(* buffer test (icf_invoke_has_ret_buf with icf_fn_meta_of) agrees.       *)
(* ===================================================================== *)

(* The write set of m2v_store_line_pre_walk at context C. *)
fun mutable_w C = ``\nm. {k | ~rma_is_readonly (readonly_mem_analyze ^C) nm k}``

(* Lowering output -> SimplifyCFG output. *)
Theorem m2v_ctx_guard_back_simplify_cfg:
  !rpolicy unit supply unit' supply' fn' a ao.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') /\
    MEM fn' unit'.cu_context.ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_ctx_guard ^(mutable_w ``unit'.cu_context``) unit'.cu_context fn' ao ==>
    ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
         MEM a (fn_insts fn) /\ m2v_ctx_guard ^(mutable_w ``unit.cu_context``) unit.cu_context fn ao
Proof
  cheat
QED

(* SimplifyCFG output -> forwarding stage output (both forwarding passes,
   each function in turn on the partly rewritten unit). *)
Theorem m2v_ctx_guard_back_forwarding:
  !rpolicy unit supply unit' supply' fn' a ao.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      unit supply = SOME (unit',supply') /\
    MEM fn' unit'.cu_context.ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_ctx_guard ^(mutable_w ``unit'.cu_context``) unit'.cu_context fn' ao ==>
    ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
         MEM a (fn_insts fn) /\ m2v_ctx_guard ^(mutable_w ``unit.cu_context``) unit.cu_context fn ao
Proof
  cheat
QED

(* The whole line and the return-size line over the forwarding stage, both
   passes, at one write set W that holds no position marked readonly at the
   stage's input. *)
Theorem m2v_store_line_forwarding_stage:
  !rp u sp u' sp' W.
    walk_input_invariant u sp /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    EVERY (o1_fn_row 0) u.cu_context.ctx_functions /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      u sp = SOME (u',sp') /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts u.cu_context.ctx_functions)) /\
    (!nm k. rma_is_readonly (readonly_mem_analyze u.cu_context) nm k ==>
            k NOTIN W nm) /\
    EVERY (m2v_no_ret_buf_copy u.cu_context) u.cu_context.ctx_functions /\
    m2v_store_line_pre_walk_at W u.cu_context /\
    EVERY (m2v_return_size_line 0) u.cu_context.ctx_functions ==>
    m2v_store_line_pre_walk_at W u'.cu_context /\
    EVERY (m2v_return_size_line 0) u'.cu_context.ctx_functions
Proof
  cheat
QED

(* Forwarding output -> DretDesugar output. *)
Theorem m2v_ctx_guard_back_dret_desugar:
  !rpolicy unit supply unit' supply' fn' a ao.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      unit supply = SOME (unit',supply') /\
    MEM fn' unit'.cu_context.ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_ctx_guard ^(mutable_w ``unit'.cu_context``) unit'.cu_context fn' ao ==>
    ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
         MEM a (fn_insts fn) /\ m2v_ctx_guard ^(mutable_w ``unit.cu_context``) unit.cu_context fn ao
Proof
  cheat
QED

(* DretDesugar output -> inliner input (DiscardAnalyses, identity). *)
Theorem m2v_ctx_guard_back_discard:
  !rpolicy unit supply unit' supply' fn' a ao.
    run_pipeline_stage rpolicy PS_DiscardAnalyses unit supply =
      SOME (unit',supply') /\
    MEM fn' unit'.cu_context.ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_ctx_guard ^(mutable_w ``unit'.cu_context``) unit'.cu_context fn' ao ==>
    ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
         MEM a (fn_insts fn) /\ m2v_ctx_guard ^(mutable_w ``unit.cu_context``) unit.cu_context fn ao
Proof
  cheat
QED

(* ===================================================================== *)
(* Inliner input -> row 0 (the inliner's output).                         *)
(* ===================================================================== *)

(* The comparison fact (new definition): every variable the output of an
   LT or GT over two tracked variables flows to, through the opcodes
   m2v_addr_member follows at row 0, is used only by ISZERO, OR or ASSERT.
   That flow is the ISZERO/OR tree under the output, so it reaches no
   write address, INVOKE argument or return operand. *)
Definition m2v_ptr_compare_confined_def:
  m2v_ptr_compare_confined P fn <=>
    !i u w b v j.
      MEM i (fn_insts fn) /\ (i.inst_opcode = LT \/ i.inst_opcode = GT) /\
      i.inst_operands = [Var u; Var w] /\
      u IN fn_pv P fn /\ w IN fn_pv P fn /\ i.inst_outputs = [b] /\
      m2v_addr_member 0 fn b v /\ MEM j (fn_insts fn) /\
      MEM (Var v) j.inst_operands ==>
      j.inst_opcode = ISZERO \/ j.inst_opcode = OR \/ j.inst_opcode = ASSERT
End

(* Supplier at the lowering output, at the lowering's pointer list, under
   the checker's typing.  Proof route: the three LT/GT the decode emitters
   put on two pointers (abiEncoder:430, :440, :441) feed ISZERO or OR,
   which feed only ISZERO, OR or ASSERT (:430-432, :440-444); the other
   emitted LT/GT (range checks, loop tests, compile_compare, Min/Max) never
   have two tracked operands (lower_value_word_kind for value operands). *)
Theorem m2v_ptr_compare_confined_lowering:
  !deploy layouts target mods art exps rp rbc unit.
    check_contract deploy layouts target mods = SOME art /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    EVERY (m2v_ptr_compare_confined
             (\nm. set (ctx_ptr_param_list unit.cu_context nm)))
      unit.cu_context.ctx_functions
Proof
  cheat
QED

(* Carries to the inliner's input, by the use map: every use at the output
   of a variable the comparison output flows to is a use of it at the
   input, and no rewrite gives such a variable a new followed successor.
   DiscardAnalyses is the identity on functions and needs no carry. *)
Theorem m2v_ptr_compare_confined_simplify_cfg:
  !rpolicy unit supply unit' supply' P.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      unit.cu_context.ctx_functions /\
    EVERY (o2_ptr_ok P) unit'.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') ==>
    EVERY (m2v_ptr_compare_confined P) unit'.cu_context.ctx_functions
Proof
  cheat
QED

Theorem m2v_ptr_compare_confined_forwarding:
  !rpolicy unit supply unit' supply' P.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      unit.cu_context.ctx_functions /\
    EVERY (o2_ptr_ok P) unit'.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      unit supply = SOME (unit',supply') ==>
    EVERY (m2v_ptr_compare_confined P) unit'.cu_context.ctx_functions
Proof
  cheat
QED

Theorem m2v_ptr_compare_confined_dret_desugar:
  !rpolicy unit supply unit' supply' P.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      unit.cu_context.ctx_functions /\
    EVERY (o2_ptr_ok P) unit'.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      unit supply = SOME (unit',supply') ==>
    EVERY (m2v_ptr_compare_confined P) unit'.cu_context.ctx_functions
Proof
  cheat
QED

Theorem m2v_reachable_invoke_ret_buf:
  !C fn i.
    ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
    MEM fn (reachable_ctx C).ctx_functions /\
    MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE ==>
    (icf_invoke_has_ret_buf (icf_fn_meta_of (reachable_ctx C))
       (reachable_ctx C).ctx_functions i <=>
     icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i)
Proof
  rpt strip_tac >> qabbrev_tac `R = reachable_ctx C` >>
  `!f. MEM f R.ctx_functions ==> MEM f C.ctx_functions /\
        fcg_is_reachable (fcg_analyze C) f.fn_name` by
    simp[Abbr `R`,reachable_ctx_def,MEM_FILTER] >>
  `!xs : ir_function list. ALL_DISTINCT (MAP (\f. f.fn_name) xs) ==>
    ALL_DISTINCT (MAP (\f. f.fn_name)
      (FILTER (\f. fcg_is_reachable (fcg_analyze C) f.fn_name) xs))` by
    (Induct >> rw[MEM_MAP,MEM_FILTER] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) R.ctx_functions)` by
    simp[Abbr `R`,reachable_ctx_def] >>
  Cases_on `icf_get_callee_name i`
  >- simp[icf_invoke_has_ret_buf_def,icf_invoke_layout_def] >>
  rename1 `icf_get_callee_name i = SOME nm` >>
  `?args. i.inst_operands = Label nm :: args` by
    (Cases_on `i.inst_operands` >> fs[icf_get_callee_name_def] >>
     rename1 `i.inst_operands = hd::args` >> Cases_on `hd` >> fs[]) >>
  `fn_directly_calls C fn.fn_name nm` by
    (simp[fn_directly_calls_def] >> qexists_tac `fn` >>
     simp[o1ScheduleDecompHelpersTheory.lookup_function_member_iff] >> metis_tac[]) >>
  `!g. MEM g C.ctx_functions /\ g.fn_name = nm ==> MEM g R.ctx_functions` by
    (rpt strip_tac >> `MEM nm (ctx_fn_names C)` by metis_tac[ctx_fn_names_def,MEM_MAP] >>
     `fcg_is_reachable (fcg_analyze C) fn.fn_name` by metis_tac[] >>
     `fcg_is_reachable (fcg_analyze C) nm` by
       (Cases_on `C.ctx_entry` >> fs[fcg_analyze_def,fcg_is_reachable_def,fcg_empty_def] >>
        rename1 `C.ctx_entry = SOME entry` >>
        mp_tac (Q.SPECL [`C`,`[entry]`,`[]`,`fcg_empty`] fcgDfsTheory.fcg_dfs_reachable_closed) >>
        simp[fcg_empty_def] >> disch_then (qspecl_then [`fn.fn_name`,`nm`] mp_tac) >>
        simp[]) >> simp[Abbr `R`,reachable_ctx_def,MEM_FILTER]) >>
  `!g. lookup_function nm R.ctx_functions = SOME g <=> lookup_function nm C.ctx_functions = SOME g` by
    (simp[o1ScheduleDecompHelpersTheory.lookup_function_member_iff] >> metis_tac[]) >>
  `lookup_function nm R.ctx_functions = lookup_function nm C.ctx_functions` by
    (Cases_on `lookup_function nm C.ctx_functions` >> Cases_on `lookup_function nm R.ctx_functions` >>
     fs[] >> metis_tac[]) >>
  Cases_on `lookup_function nm C.ctx_functions`
  >- fs[icf_invoke_has_ret_buf_def,icf_invoke_layout_def,GSYM lookup_function_def] >>
  rename1 `lookup_function nm C.ctx_functions = SOME g` >>
  `MEM g C.ctx_functions /\ g.fn_name = nm` by
    metis_tac[o1ScheduleDecompHelpersTheory.lookup_function_member_iff] >>
  `MEM g R.ctx_functions` by metis_tac[] >>
  `!A f. ALL_DISTINCT (MAP (\h. h.fn_name) A.ctx_functions) /\ MEM f A.ctx_functions ==>
     FLOOKUP (icf_fn_meta_of A) f.fn_name = SOME (icf_fn_meta_of_fn f)` by
    (rpt strip_tac >> rewrite_tac[icf_fn_meta_of_def,FOLDL_FUPDATE_LIST] >>
     irule alistTheory.mem_to_flookup >> simp[MAP_MAP_o,combinTheory.o_DEF,MEM_MAP] >> metis_tac[]) >>
  `FLOOKUP (icf_fn_meta_of R) nm = FLOOKUP (icf_fn_meta_of C) nm` by metis_tac[] >>
  fs[icf_invoke_has_ret_buf_def,icf_invoke_layout_def,GSYM lookup_function_def]
QED

(* The line moves from a context to its reachable part.  For a reachable
   function every context read in the guard, the reads and the writes is
   local to its reachable callees: icf_invoke_has_ret_buf looks up the
   callee by name (FIND, and the last binding in icf_fn_meta_of), and a
   callee of a reachable function present in C is reachable
   (fcg_analyze_reachable_sound, fcg_analyze_reachable_complete).  The
   readonly analysis is the one global read: rma_analyze_fn reads only the
   callee entries and the callee's presence, so the result over C cut to
   the reachable names is a post-fixpoint over reachable_ctx C and the
   result over reachable_ctx C is one over C; (A) at both contexts makes
   the two agree on reachable names.  (A) is the pair row's owed analysis
   lemma, taken as a hypothesis as in the inliner texts below. *)
Theorem m2v_store_line_pre_walk_reachable:
  !C.
    ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
    (!C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
     !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
             ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
                 k < LENGTH
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f) /\
                 EL k
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
          !nm k. rma_is_readonly st nm k ==>
                 rma_is_readonly (readonly_mem_analyze C0) nm k) /\
    m2v_store_line_pre_walk C ==>
    m2v_store_line_pre_walk (reachable_ctx C)
Proof
  rpt strip_tac >> qabbrev_tac `R = reachable_ctx C` >>
  qabbrev_tac `st = DRESTRICT (readonly_mem_analyze C)
    (set (MAP (\f. f.fn_name) R.ctx_functions))` >>
  `!f. MEM f R.ctx_functions ==> MEM f C.ctx_functions /\
        fcg_is_reachable (fcg_analyze C) f.fn_name` by
    simp[Abbr `R`,reachable_ctx_def,MEM_FILTER] >>
  `!xs : ir_function list. ALL_DISTINCT (MAP (\f. f.fn_name) xs) ==>
    ALL_DISTINCT (MAP (\f. f.fn_name)
      (FILTER (\f. fcg_is_reachable (fcg_analyze C) f.fn_name) xs))` by
    (Induct >> rw[MEM_MAP,MEM_FILTER] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) R.ctx_functions)` by
    simp[Abbr `R`,reachable_ctx_def] >>
  `!nm k. rma_is_readonly st nm k ==> rma_is_readonly (readonly_mem_analyze R) nm k` by
    (qpat_x_assum `!C0. ALL_DISTINCT _ ==> _` (qspec_then `R` mp_tac) >>
     asm_rewrite_tac[] >> disch_then (qspec_then `st` mp_tac) >>
     impl_tac >- (simp[Abbr `st`,Abbr `R`] >> metis_tac[rma_reachable_table_supported]) >> simp[]) >>
  `!nm k. MEM nm (MAP (\f. f.fn_name) R.ctx_functions) /\
          rma_is_readonly (readonly_mem_analyze C) nm k ==>
          rma_is_readonly st nm k` by
    simp[Abbr `st`,readonlyMemoryArgsSoundTheory.rma_is_readonly_iff,FLOOKUP_DRESTRICT] >>
  `!n m. fcg_is_reachable (fcg_analyze C) n /\ fn_directly_calls C n m /\
         MEM m (ctx_fn_names C) ==> fcg_is_reachable (fcg_analyze C) m` by
    (Cases_on `C.ctx_entry` >> simp[fcg_analyze_def,fcg_is_reachable_def,fcg_empty_def] >>
     rename1 `C.ctx_entry = SOME entry` >>
     mp_tac (Q.SPECL [`C`,`[entry]`,`[]`,`fcg_empty`] fcgDfsTheory.fcg_dfs_reachable_closed) >>
     simp[fcg_empty_def]) >>
  `!f i nm k. MEM f R.ctx_functions /\ MEM i (fn_insts f) /\ i.inst_opcode = INVOKE /\
         icf_get_callee_name i = SOME nm /\ rma_is_readonly (readonly_mem_analyze C) nm k ==>
         rma_is_readonly (readonly_mem_analyze R) nm k` by
    (rpt strip_tac >> `?g. MEM g C.ctx_functions /\ g.fn_name = nm` by
       metis_tac[rma_readonly_mark_in_context] >>
     `?args. i.inst_operands = Label nm :: args` by
       (Cases_on `i.inst_operands` >> fs[icf_get_callee_name_def] >>
        rename1 `i.inst_operands = hd::args` >> Cases_on `hd` >> fs[]) >>
     `fn_directly_calls C f.fn_name nm` by
       (simp[fn_directly_calls_def] >> qexists_tac `f` >>
        simp[o1ScheduleDecompHelpersTheory.lookup_function_member_iff] >> metis_tac[]) >>
     `fcg_is_reachable (fcg_analyze C) nm` by metis_tac[ctx_fn_names_def,MEM_MAP] >>
     `MEM nm (MAP (\g. g.fn_name) R.ctx_functions)` by
       (simp[Abbr `R`,reachable_ctx_def,MEM_MAP,MEM_FILTER] >> metis_tac[]) >> metis_tac[]) >>
  `!f i. MEM f R.ctx_functions /\ MEM i (fn_insts f) /\ i.inst_opcode = INVOKE ==>
     (icf_invoke_has_ret_buf (icf_fn_meta_of R) R.ctx_functions i <=>
      icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i)` by
    (simp[Abbr `R`] >> metis_tac[m2v_reachable_invoke_ret_buf]) >>
  `!f i ao. MEM f R.ctx_functions /\ MEM i (fn_insts f) ==>
    (m2v_ctx_read R f ao i <=> m2v_ctx_read C f ao i) /\
    (m2v_ctx_write R f ao i <=> m2v_ctx_write C f ao i)` by
    (rpt strip_tac >> Cases_on `i.inst_opcode = INVOKE` >>
     asm_simp_tac bool_ss [m2v_ctx_read_def,m2v_ctx_write_def] >> metis_tac[]) >>
  `!f ao. MEM f R.ctx_functions /\
    m2v_ctx_guard (\nm. {k | ~rma_is_readonly (readonly_mem_analyze R) nm k}) R f ao ==>
    m2v_ctx_guard (\nm. {k | ~rma_is_readonly (readonly_mem_analyze C) nm k}) C f ao` by
    (simp[m2v_ctx_guard_def,m2v_mutable_arg_guard_def] >> metis_tac[]) >>
  `!f bb j. MEM bb f.fn_blocks /\ j < LENGTH bb.bb_instructions ==>
    MEM (EL j bb.bb_instructions) (fn_insts f)` by metis_tac[EL_MEM,MEM_fn_insts] >>
  `!f path j q w. fn_path_inst_before f path j q w ==> MEM w (fn_insts f)` by
    (rpt gen_tac >> Cases_on `q` >> simp[fn_path_inst_before_def] >> metis_tac[]) >>
  fs[m2v_store_line_pre_walk_def,m2v_store_line_pre_walk_at_def,EVERY_MEM] >>
  conj_tac
  >- (rpt strip_tac >> rename1 `MEM f R.ctx_functions` >>
      `m2v_store_line_ctx (\nm. {k | ~rma_is_readonly (readonly_mem_analyze C) nm k}) C f` by metis_tac[] >>
      fs[m2v_store_line_ctx_def] >> rpt strip_tac >>
      rename1 `a.inst_outputs = [ao]` >> rename1 `j < LENGTH bb.bb_instructions` >>
      rename1 `is_fn_path f path` >>
      qpat_x_assum `!a ao. MEM a (fn_insts f) /\ _ ==> _`
        (qspecl_then [`a`,`ao`] mp_tac) >> impl_tac >- metis_tac[] >>
      disch_then (qspecl_then [`bb`,`j`,`path`] mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >> metis_tac[]) >>
  rpt strip_tac >> rename1 `MEM fn R.ctx_functions` >>
  rename1 `a.inst_outputs = [ao]` >> rename1 `EL 1 i.inst_operands = Var v` >>
  rename1 `MEM g R.ctx_functions` >>
  qpat_x_assum `!fn a ao i v g. MEM fn C.ctx_functions /\ _ ==> _`
    (qspecl_then [`fn`,`a`,`ao`,`i`,`v`,`g`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  qexists_tac `p` >> simp[] >> conj_tac
  >- (fs[m2v_callee_ret_line_def] >> rpt strip_tac >>
      rename1 `j < LENGTH bb.bb_instructions` >> rename1 `is_fn_path g path` >>
      qpat_x_assum `!bb j path. MEM bb g.fn_blocks /\ _ ==> _`
        (qspecl_then [`bb`,`j`,`path`] mp_tac) >>
      impl_tac >- simp[] >> strip_tac >> metis_tac[]) >>
  fs[m2v_ret_buf_uses_def] >> rpt strip_tac >>
  rename1 `MEM use_i (fn_insts g)` >> rename1 `MEM (Var u) use_i.inst_operands` >>
  qpat_x_assum `!i u. MEM i (fn_insts g) /\ _ ==> _`
    (qspecl_then [`use_i`,`u`] mp_tac) >> impl_tac >- simp[] >> metis_tac[]
QED

(* The guard-back across the inliner is stated per splice, so that the
   origin of a cloned allocation is the callee of that splice and its
   prefix is that splice's prefix, as the landed origin lemmas give them
   (inline_one_site_nonphi_origin, inline_call_site_fields_origin,
   clone_function_inst_origin).  Everything lives in the reachable part of
   each context: row 0 is stated after the unreachable-function prune.

   The INVOKE arms (return buffer, mutable argument) at the output of one
   inline_at_site step.  The last two hypotheses are the readonly-invoke
   pair row's owed analysis lemmas, taken as hypotheses, each naming that
   row as its supplier:
   - (A) on every context with distinct names: the analysis loop ends and
     its result lies above every post-fixpoint (owed: pair row,
     termination and greatest post-fixpoint of rma_analyze);
   - (B) the per-function analysis is monotone in the readonly state
     (owed: pair row, monotonicity of rma_analyze_fn). *)
Theorem m2v_ctx_guard_back_inline_invoke:
  !C reach callee site_id ist fns' ist' P fn' a ao.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY fn_inst_wf C.ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      (reachable_ctx C).ctx_functions /\
    inline_at_site reach callee site_id C.ctx_functions ist = (fns',ist') /\
    (!C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
     !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
             ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
                 k < LENGTH
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f) /\
                 EL k
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
          !nm k. rma_is_readonly st nm k ==>
                 rma_is_readonly (readonly_mem_analyze C0) nm k) /\
    (!functions st st' defs info f k.
       (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
       k < LENGTH (rma_analyze_fn functions st defs info f) /\
       EL k (rma_analyze_fn functions st defs info f) ==>
       k < LENGTH (rma_analyze_fn functions st' defs info f) /\
       EL k (rma_analyze_fn functions st' defs info f)) /\
    MEM fn' (reachable_ctx (C with ctx_functions := fns')).ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    ((?i v. MEM i (fn_insts fn') /\ i.inst_opcode = INVOKE /\
            1 < LENGTH i.inst_operands /\ EL 1 i.inst_operands = Var v /\
            m2v_addr_member 0 fn' ao v /\
            icf_invoke_has_ret_buf
              (icf_fn_meta_of (reachable_ctx (C with ctx_functions := fns')))
              (reachable_ctx (C with ctx_functions := fns')).ctx_functions i) \/
     m2v_mutable_arg_guard ^(mutable_w ``reachable_ctx (C with ctx_functions := fns')``) (reachable_ctx (C with ctx_functions := fns')) 0
       fn' ao) ==>
    ?fn. MEM fn (reachable_ctx C).ctx_functions /\ fn.fn_name = fn'.fn_name /\
      ((MEM a (fn_insts fn) /\ m2v_ctx_guard ^(mutable_w ``reachable_ctx C``) (reachable_ctx C) fn ao) \/
       ?a0 ao0.
         inline_one_site fn callee site_id ist = SOME (fn',ist') /\
         MEM a0 (fn_insts callee) /\ a0.inst_opcode = ALLOCA /\
         a0.inst_outputs = [ao0] /\ a0.inst_operands = [Lit (32w : bytes32)] /\
         ao = STRCAT (inline_prefix ist.is_inline_count) ao0 /\
         m2v_ctx_guard ^(mutable_w ``reachable_ctx C``) (reachable_ctx C) callee ao0)
Proof
  cheat
QED

(* The MSTORE arm at the output of one inline_at_site step.  A store the
   splice brings in through a parameter makes the slot mutable at the
   input (landed soundness of the readonly analysis), so no (A) or (B). *)
Theorem m2v_ctx_guard_back_inline_mstore:
  !C reach callee site_id ist fns' ist' P fn' a ao.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY fn_inst_wf C.ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      (reachable_ctx C).ctx_functions /\
    inline_at_site reach callee site_id C.ctx_functions ist = (fns',ist') /\
    MEM fn' (reachable_ctx (C with ctx_functions := fns')).ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    (?st v x. MEM st (fn_insts fn') /\ st.inst_opcode = MSTORE /\
              st.inst_operands = [Var v; x] /\ m2v_addr_member 0 fn' ao v) ==>
    ?fn. MEM fn (reachable_ctx C).ctx_functions /\ fn.fn_name = fn'.fn_name /\
      ((MEM a (fn_insts fn) /\ m2v_ctx_guard ^(mutable_w ``reachable_ctx C``) (reachable_ctx C) fn ao) \/
       ?a0 ao0.
         inline_one_site fn callee site_id ist = SOME (fn',ist') /\
         MEM a0 (fn_insts callee) /\ a0.inst_opcode = ALLOCA /\
         a0.inst_outputs = [ao0] /\ a0.inst_operands = [Lit (32w : bytes32)] /\
         ao = STRCAT (inline_prefix ist.is_inline_count) ao0 /\
         m2v_ctx_guard ^(mutable_w ``reachable_ctx C``) (reachable_ctx C) callee ao0)
Proof
  cheat
QED

(* One inline_at_site step, whole: the two arm lemmas, by cases on
   m2v_ctx_guard at the output. *)
Theorem m2v_ctx_guard_back_inline_site:
  !C reach callee site_id ist fns' ist' P fn' a ao.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY fn_inst_wf C.ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      (reachable_ctx C).ctx_functions /\
    inline_at_site reach callee site_id C.ctx_functions ist = (fns',ist') /\
    (!C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
     !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
             ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
                 k < LENGTH
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f) /\
                 EL k
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
          !nm k. rma_is_readonly st nm k ==>
                 rma_is_readonly (readonly_mem_analyze C0) nm k) /\
    (!functions st st' defs info f k.
       (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
       k < LENGTH (rma_analyze_fn functions st defs info f) /\
       EL k (rma_analyze_fn functions st defs info f) ==>
       k < LENGTH (rma_analyze_fn functions st' defs info f) /\
       EL k (rma_analyze_fn functions st' defs info f)) /\
    MEM fn' (reachable_ctx (C with ctx_functions := fns')).ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_ctx_guard ^(mutable_w ``reachable_ctx (C with ctx_functions := fns')``) (reachable_ctx (C with ctx_functions := fns')) fn' ao ==>
    ?fn. MEM fn (reachable_ctx C).ctx_functions /\ fn.fn_name = fn'.fn_name /\
      ((MEM a (fn_insts fn) /\ m2v_ctx_guard ^(mutable_w ``reachable_ctx C``) (reachable_ctx C) fn ao) \/
       ?a0 ao0.
         inline_one_site fn callee site_id ist = SOME (fn',ist') /\
         MEM a0 (fn_insts callee) /\ a0.inst_opcode = ALLOCA /\
         a0.inst_outputs = [ao0] /\ a0.inst_operands = [Lit (32w : bytes32)] /\
         ao = STRCAT (inline_prefix ist.is_inline_count) ao0 /\
         m2v_ctx_guard ^(mutable_w ``reachable_ctx C``) (reachable_ctx C) callee ao0)
Proof
  cheat
QED

(* M across one splice, from a caller pointer root (an allocation or a
   pointer parameter): a member at the output
   is a member at the input, or the image of a callee member reached
   through the parameter bound to an argument that is a member.  No member
   flows back through a return: the callee's tracked values are no return
   operands (the row) and its comparison trees end in ISZERO, OR, ASSERT
   (the fact). *)
Theorem m2v_addr_member_inline_caller:
  !P caller callee site_id ist caller' ist' ao v.
    wf_function caller /\ fn_inst_wf caller /\
    wf_function callee /\ fn_inst_wf callee /\
    o2_ptr_ok P caller /\ o2_ptr_ok P callee /\ param_layout_ok callee /\
    m2v_ptr_compare_confined P caller /\ m2v_ptr_compare_confined P callee /\
    (!j x. MEM j (fn_insts caller) /\
           (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
           !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') /\
    ao IN ptr_roots P caller /\
    m2v_addr_member 0 caller' ao v ==>
    m2v_addr_member 0 caller ao v \/
    ?call args k u pinst p v0.
      MEM call (fn_insts caller) /\ call.inst_id = site_id /\
      decode_invoke call = SOME (callee.fn_name,args) /\
      k < LENGTH args /\ EL k args = Var u /\ m2v_addr_member 0 caller ao u /\
      MEM pinst (fn_insts callee) /\ pinst.inst_opcode = PARAM /\
      param_inst_at k pinst /\ pinst.inst_outputs = [p] /\
      m2v_addr_member 0 callee p v0 /\
      v = STRCAT (inline_prefix ist.is_inline_count) v0
Proof
  cheat
QED

(* M across one splice, from a cloned allocation: the image of the
   callee's flow from the original allocation. *)
Theorem m2v_addr_member_inline_clone:
  !P caller callee site_id ist caller' ist' a0 ao0 v.
    wf_function caller /\ fn_inst_wf caller /\
    wf_function callee /\ fn_inst_wf callee /\
    o2_ptr_ok P caller /\ o2_ptr_ok P callee /\ param_layout_ok callee /\
    m2v_ptr_compare_confined P caller /\ m2v_ptr_compare_confined P callee /\
    (!j x. MEM j (fn_insts caller) /\
           (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
           !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') /\
    MEM a0 (fn_insts callee) /\ a0.inst_opcode = ALLOCA /\
    a0.inst_outputs = [ao0] /\
    m2v_addr_member 0 caller'
      (STRCAT (inline_prefix ist.is_inline_count) ao0) v ==>
    ?v0. v = STRCAT (inline_prefix ist.is_inline_count) v0 /\
         m2v_addr_member 0 callee ao0 v0
Proof
  cheat
QED

(* Every return of callee has the output count of each INVOKE of it in
   caller.  Stated once; inline_support's conjunct in the walk-input text is
   this over every reachable pair, beside IS_SOME (fn_retpc_param callee). *)
Definition invoke_return_tie_def:
  invoke_return_tie caller callee <=>
    !inst args.
      MEM inst (fn_insts caller) /\ inst.inst_opcode = INVOKE /\
      inst.inst_operands = Label callee.fn_name :: args ==>
      EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
        (fn_return_insts callee)
End

(* The rotated operands of each INVOKE of callee in caller match callee's
   entry parameters: the second clause of inline_entry_param_layout in the
   walk-input text, read for one pair. *)
Definition invoke_param_arity_def:
  invoke_param_arity caller callee <=>
    !inst args.
      MEM inst (fn_insts caller) /\ inst.inst_opcode = INVOKE /\
      inst.inst_operands = Label callee.fn_name :: args ==>
      LENGTH (rotate_invoke_ops inst.inst_operands) =
        LENGTH (FILTER (\i. is_param_opcode i.inst_opcode)
                  (fn_entry_insts callee))
End

Theorem trial_inline_site_selected_call[local]:
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  call = EL idx (EL b caller.fn_blocks).bb_instructions ==>
  MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
  call.inst_id = site /\ ?args. call.inst_operands = Label callee.fn_name :: args
Proof
  strip_tac >> drule find_invoke_site_indices >> simp[] >> strip_tac >>
  metis_tac[MEM_fn_insts, EL_MEM]
QED

Theorem m2v_inline_caller_write_member:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  (!i x. MEM i (fn_insts caller) /\ MEM x i.inst_outputs ==>
         !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
  invoke_return_tie caller callee /\
  MEM a (fn_insts caller) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
  !w. m2v_write_member 0 caller ao w ==> m2v_write_member 0 out ao w
Proof
  strip_tac >>
  qabbrev_tac `call = EL idx (EL b caller.fn_blocks).bb_instructions` >>
  `MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
   call.inst_id = site /\ ?args. call.inst_operands = Label callee.fn_name :: args` by
    (drule trial_inline_site_selected_call >> simp[Abbr `call`]) >>
  `EVERY (\r. raw_return_user_arity r = SOME (LENGTH call.inst_outputs))
     (fn_return_insts callee)` by fs[invoke_return_tie_def] >>
  gen_tac >> strip_tac >> irule m2v_inline_retained_write_member >>
  qexistsl_tac [`a`, `b`, `callee`, `caller`, `idx`, `ist`, `ist'`, `site`] >>
  simp[] >> rpt strip_tac >- metis_tac[] >>
  irule m2v_inline_old_writer_count >>
  qexistsl_tac [`b`, `callee`, `idx`, `ist`, `ist'`, `site`] >>
  fs[Abbr `call`]
QED

Theorem m2v_write_member_root_writer_count:
  !k fn ao w. m2v_write_member k fn ao w ==>
    LENGTH (FILTER (\d. MEM ao d.inst_outputs) (fn_insts fn)) = 1
Proof
  ntac 3 gen_tac >> ho_match_mp_tac m2v_write_member_ind >> simp[]
QED

(* W across one splice, from a caller allocation: the caller's members stay
   members, and a callee member of the parameter bound to an argument in
   the caller's W enters W under the splice's prefix (PARAM becomes a singly
   defined ASSIGN of the argument).  Distinct ids name the inlined call.
   Suppliers at the splice: invoke_return_tie and invoke_param_arity are
   projections of the reachable INVOKE clause of inliner_shape_ok_at
   ShapeO2 of the splice's context (5-15 lines each), supplied at the
   inliner's input by o2_inline_input_shape and carried by
   inline_at_site_shape_ok at ShapeO2 and function_inliner_loop_shape_o2.
   param_inst_at k fixes a parameter only by Lit (n2w k), while the splice
   binds by position: the entry bound keeps every parameter index and k
   (k < LENGTH args < the entry's parameter count) below the word size.  It is
   the 19 Dec O2-entry count check's instruction count, which bounds the
   entry block at the inliner's input; inline_at_site_entry_length carries
   the entry form from site to site (inlining grows the caller's
   instruction count, never its entry block). *)
Theorem m2v_write_member_inline_caller:
  !caller callee site_id ist caller' ist' a ao.
    wf_function caller /\ fn_inst_wf caller /\
    wf_function callee /\ fn_inst_wf callee /\ param_layout_ok callee /\
    LENGTH (fn_entry_insts callee) < dimword (:256) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts caller)) /\
    (!j x. MEM j (fn_insts caller) /\
           (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
           !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
    invoke_return_tie caller callee /\ invoke_param_arity caller callee /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') /\
    MEM a (fn_insts caller) /\ a.inst_opcode = ALLOCA /\
    a.inst_outputs = [ao] ==>
    (!w. m2v_write_member 0 caller ao w ==> m2v_write_member 0 caller' ao w) /\
    (!call args k u pinst p w0.
       MEM call (fn_insts caller) /\ call.inst_id = site_id /\
       decode_invoke call = SOME (callee.fn_name,args) /\
       k < LENGTH args /\ EL k args = Var u /\ m2v_write_member 0 caller ao u /\
       MEM pinst (fn_insts callee) /\ pinst.inst_opcode = PARAM /\
       param_inst_at k pinst /\ pinst.inst_outputs = [p] /\
       m2v_write_member 0 callee p w0 ==>
       m2v_write_member 0 caller' ao
         (STRCAT (inline_prefix ist.is_inline_count) w0))
Proof
  rpt gen_tac >> strip_tac >>
  `?b idx. find_invoke_site callee.fn_name site_id caller.fn_blocks 0 = SOME (b,idx)` by
    (drule inline_one_site_cases >> metis_tac[]) >>
  `!w. m2v_write_member 0 caller ao w ==> m2v_write_member 0 caller' ao w` by
    (gen_tac >> strip_tac >> drule m2v_inline_caller_write_member >>
     disch_then drule >> metis_tac[]) >>
  asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `selected = EL idx (EL b caller.fn_blocks).bb_instructions` >>
  `MEM selected (fn_insts caller) /\ selected.inst_opcode = INVOKE /\
   selected.inst_id = site_id` by
    (drule trial_inline_site_selected_call >> simp[Abbr `selected`]) >>
  `call = selected` by
    (qspec_then `\i. i.inst_id` mp_tac mem2varProofsTheory.ALL_DISTINCT_MAP_IMP >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `call = selected` SUBST_ALL_TAC >>
  `selected.inst_operands = Label callee.fn_name :: args` by
    fs[decode_invoke_def, AllCaseEqs()] >>
  `LENGTH (rotate_invoke_ops selected.inst_operands) =
   LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))` by
    (fs[invoke_param_arity_def] >> metis_tac[]) >>
  `EVERY (\r. raw_return_user_arity r = SOME (LENGTH selected.inst_outputs))
     (fn_return_insts callee)` by fs[invoke_return_tie_def] >>
  `!x. LENGTH (FILTER (\i. MEM (STRCAT (inline_prefix ist.is_inline_count) x)
               i.inst_outputs) (fn_insts caller')) =
       LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts callee))` by
    (gen_tac >> irule m2v_inline_prefixed_writer_count >> simp[] >>
     qexistsl_tac [`b`, `caller`, `idx`, `ist'`, `site_id`] >>
     fs[Abbr `selected`] >> metis_tac[]) >>
  `?q. MEM q (fn_insts caller') /\ q.inst_opcode = ASSIGN /\
       q.inst_operands = [Var u] /\
       q.inst_outputs = [STRCAT (inline_prefix ist.is_inline_count) p]` by
    (irule m2v_inline_clone_param_assign >>
     qexistsl_tac [`args`, `b`, `selected`, `callee`, `caller`,
                   `pinst`, `idx`, `ist'`, `k`, `site_id`] >>
     fs[Abbr `selected`]) >>
  `m2v_write_member 0 caller' ao (STRCAT (inline_prefix ist.is_inline_count) p)` by
    (irule m2v_write_member_assign >> conj_tac
     >- (simp[] >> metis_tac[m2v_write_member_root_writer_count]) >>
     qexistsl_tac [`q`, `u`] >> simp[]) >>
  irule m2v_inline_cloned_write_member_from_seed >> qexistsl_tac [`callee`, `p`] >>
  simp[] >> rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
  drule m2v_inline_clone_copy_fields >> disch_then drule >> simp[] >>
  disch_then (qspec_then `i` mp_tac) >> simp[]
QED

(* W across one splice, from a cloned allocation: the image of the callee's
   W under the splice's prefix. *)
Theorem m2v_write_member_inline_clone:
  !caller callee site_id ist caller' ist' a0 ao0 w0.
    wf_function caller /\ fn_inst_wf caller /\
    wf_function callee /\ fn_inst_wf callee /\
    (!j x. MEM j (fn_insts caller) /\
           (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
           !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') /\
    MEM a0 (fn_insts callee) /\ a0.inst_opcode = ALLOCA /\
    a0.inst_outputs = [ao0] /\ m2v_write_member 0 callee ao0 w0 ==>
    m2v_write_member 0 caller'
      (STRCAT (inline_prefix ist.is_inline_count) ao0)
      (STRCAT (inline_prefix ist.is_inline_count) w0)
Proof
  cheat
QED

(* The comparison fact across one inline_at_site step.  Clones keep their
   opcodes; a PARAM turned ASSIGN reads an INVOKE argument and a RET or
   RETFMP turned ASSIGN reads a return operand, neither of which a tree
   member is at the input; a comparison newly over two tracked operands
   would need a tracked argument at an untracked parameter (the row's
   INVOKE clause) or a tracked return operand (its operand clause). *)
Theorem m2v_ptr_compare_confined_inline_site:
  !C reach callee site_id ist fns' ist' P.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY fn_inst_wf C.ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      (reachable_ctx C).ctx_functions /\
    inline_at_site reach callee site_id C.ctx_functions ist = (fns',ist') ==>
    EVERY (m2v_ptr_compare_confined P)
      (reachable_ctx (C with ctx_functions := fns')).ctx_functions
Proof
  cheat
QED

(* After a round inlines the candidate at every recorded site, no reachable
   function calls it, so removing it leaves the reachable part unchanged. *)
Theorem inline_candidate_remove_reachable_ctx:
  !C callee ist C' ist'.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    MEM callee (reachable_ctx C).ctx_functions /\
    0 < LENGTH (fcg_get_call_sites (fcg_analyze C) callee.fn_name) /\
    inline_candidate C (fcg_analyze C) callee ist = (C',ist') ==>
    reachable_ctx (remove_function callee.fn_name C') = reachable_ctx C'
Proof
  cheat
QED

(* The pre-walk line across one inline_at_site step, on the reachable
   part.  It reads the guard back through m2v_ctx_guard_back_inline_site
   and moves the line from the origin allocation to its copy. *)
Theorem m2v_store_line_pre_walk_inline_site:
  !C reach callee site_id ist fns' ist' P.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY fn_inst_wf C.ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      (reachable_ctx C).ctx_functions /\
    inline_at_site reach callee site_id C.ctx_functions ist = (fns',ist') /\
    (!C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
     !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
             ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
                 k < LENGTH
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f) /\
                 EL k
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
          !nm k. rma_is_readonly st nm k ==>
                 rma_is_readonly (readonly_mem_analyze C0) nm k) /\
    (!functions st st' defs info f k.
       (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
       k < LENGTH (rma_analyze_fn functions st defs info f) /\
       EL k (rma_analyze_fn functions st defs info f) ==>
       k < LENGTH (rma_analyze_fn functions st' defs info f) /\
       EL k (rma_analyze_fn functions st' defs info f)) /\
    m2v_store_line_pre_walk (reachable_ctx C) ==>
    m2v_store_line_pre_walk (reachable_ctx (C with ctx_functions := fns'))
Proof
  cheat
QED

(* The inliner stage: the pre-walk line on the reachable part of its input
   gives it on the reachable part of its output, which is the context the
   unreachable-function prune keeps.  Proof: induction over the rounds and,
   inside a round, over its sites, carrying the line, the comparison fact,
   reachability, and the inliner's shape and pointer facts by their
   per-splice carries; each removal by inline_candidate_remove_reachable_ctx. *)
Theorem m2v_store_line_pre_walk_inline:
  !rpolicy th unit supply unit' supply' P W.
    inliner_shape_ok_at ShapeO2 unit.cu_context /\
    inliner_scoped_input_guard unit.cu_context /\
    fmp_free_ctx unit.cu_context /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    inline_ptr_ok P W (reachable_ctx unit.cu_context) /\
    EVERY (\fn. fn_defs_reach_uses fn /\
                o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
                ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn))
      unit.cu_context.ctx_functions /\
    EVERY (m2v_ptr_compare_confined P)
      (reachable_ctx unit.cu_context).ctx_functions /\
    run_pipeline_stage rpolicy (PS_InlineFunctions th) unit supply =
      SOME (unit',supply') /\
    (!C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
     !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
             ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
                 k < LENGTH
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f) /\
                 EL k
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
          !nm k. rma_is_readonly st nm k ==>
                 rma_is_readonly (readonly_mem_analyze C0) nm k) /\
    (!functions st st' defs info f k.
       (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
       k < LENGTH (rma_analyze_fn functions st defs info f) /\
       EL k (rma_analyze_fn functions st defs info f) ==>
       k < LENGTH (rma_analyze_fn functions st' defs info f) /\
       EL k (rma_analyze_fn functions st' defs info f)) /\
    m2v_store_line_pre_walk (reachable_ctx unit.cu_context) ==>
    m2v_store_line_pre_walk (reachable_ctx unit'.cu_context)
Proof
  cheat
QED

(* ===================================================================== *)
(* The split at row 0: the pre-walk witness (jo = SOME j) before the     *)
(* walk, the walk witness (jo = NONE) in it, and the bridge between.     *)
(* Statements only.                                                       *)
(* ===================================================================== *)

(* ----- Bridge: the SCCP relation from the start --------------------- *)

(* The relation, coarse run a and fine run b: executability equal, b's
   targets among a's, and every constant of a the same constant in b.  It
   is kept by every instruction but DJMP: ASSIGN copies, a fold is a
   constant only from constants (const_eval_ops), a JNZ on a constant
   picks the same target, otherwise a takes both.  The bridge starts a at
   start and b at start run through a terminator-free prefix, whose
   targets stay empty (targets only accumulate, with |++). *)
Theorem trial_const_try_fold_outputs:
  const_try_fold opc sl ops = CL_Const w /\
  (!v c. const_lookup sl v = CL_Const c ==> const_lookup sl' v = CL_Const c) ==>
  const_try_fold opc sl' ops = CL_Const w
Proof
  qsuff_tac `!ops ws. const_eval_ops sl ops = EvalConsts ws /\
    (!v c. const_lookup sl v = CL_Const c ==> const_lookup sl' v = CL_Const c) ==>
    const_eval_ops sl' ops = EvalConsts ws`
  >- (strip_tac >> simp[const_try_fold_def,AllCaseEqs()] >> metis_tac[]) >>
  Induct >> simp[const_eval_ops_def] >> rpt strip_tac >>
  Cases_on `const_eval_operand sl h` >> gvs[] >>
  Cases_on `const_eval_ops sl ops` >> gvs[] >>
  `const_eval_operand sl' h = CL_Const c` by
    (Cases_on `h` >> gvs[const_eval_operand_def]) >>
  simp[] >> metis_tac[]
QED

Theorem trial_bottom_lookup:
  FLOOKUP (FOLDL (\m v. m |+ (v,CL_Bottom)) l outs) x =
    if MEM x outs then SOME CL_Bottom else FLOOKUP l x
Proof
  Cases_on `MEM x outs` >> simp[foldl_fupdate_bottom]
QED

Theorem trial_const_operand_refine:
  (!x c. const_lookup a x = CL_Const c ==> const_lookup b x = CL_Const c) /\
  const_eval_operand a op = CL_Const c ==>
  const_eval_operand b op = CL_Const c
Proof
  Cases_on `op` >> simp[const_eval_operand_def]
QED

Theorem trial_const_update_refine[local]:
  (!x c. const_lookup a x = CL_Const c ==> const_lookup b x = CL_Const c) /\
  (!c. av = CL_Const c ==> bv = CL_Const c) ==>
  !x c. const_lookup (a |+ (out,av)) x = CL_Const c ==>
    const_lookup (b |+ (out,bv)) x = CL_Const c
Proof
  strip_tac >> rpt gen_tac >> Cases_on `x = out` >> gvs[const_lookup_def,FLOOKUP_UPDATE]
QED

Theorem trial_const_forget_refine[local]:
  (!x c. const_lookup a x = CL_Const c ==> const_lookup b x = CL_Const c) ==>
  !x c. const_lookup (FOLDL (\l v. l |+ (v,CL_Bottom)) a outs) x = CL_Const c ==>
    const_lookup (FOLDL (\l v. l |+ (v,CL_Bottom)) b outs) x = CL_Const c
Proof
  strip_tac >> rpt gen_tac >> Cases_on `MEM x outs` >> gvs[const_lookup_def,trial_bottom_lookup]
QED

Theorem trial_sccp_inst_const_refine[local]:
  a.sl_executable = b.sl_executable /\
  (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) ==>
  !x c. const_lookup (sccp_transfer_inst fn i a).sl_vals x = CL_Const c ==>
    const_lookup (sccp_transfer_inst fn i b).sl_vals x = CL_Const c
Proof
  strip_tac >> Cases_on `a.sl_executable` >> Cases_on `i.inst_opcode = PHI` >>
  gvs[sccp_transfer_inst_def] >> IF_CASES_TAC >> simp[] >>
  Cases_on `i.inst_outputs` >> simp[] >> Cases_on `i.inst_opcode = ASSIGN` >> simp[] >>
  BasicProvers.EVERY_CASE_TAC >> simp[] >>
  rpt (match_mp_tac trial_const_update_refine >> simp[]) >>
  rpt (match_mp_tac trial_const_forget_refine >> simp[]) >>
  rpt strip_tac >>
  FIRST [irule trial_const_operand_refine >> qexists_tac `a.sl_vals` >> simp[],
         irule trial_const_try_fold_outputs >> qexists_tac `a.sl_vals` >> simp[],
         gvs[const_lookup_def,FLOOKUP_UPDATE,AllCaseEqs()]]
QED

Theorem trial_sccp_inst_targets_refine[local]:
  i.inst_opcode <> DJMP /\ a.sl_executable = b.sl_executable /\
  FDOM b.sl_targets SUBSET FDOM a.sl_targets /\
  (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) ==>
  FDOM (sccp_transfer_inst fn i b).sl_targets SUBSET FDOM (sccp_transfer_inst fn i a).sl_targets
Proof
  strip_tac >> Cases_on `a.sl_executable` >> Cases_on `i.inst_opcode = PHI` >> gvs[sccp_transfer_inst_def] >>
  Cases_on `is_terminator i.inst_opcode` >> gvs[]
  >- (Cases_on `i.inst_opcode = JNZ`
      >- (gvs[] >> Cases_on `i.inst_operands` >> gvs[FDOM_FUPDATE_LIST] >>
          rename1 `i.inst_operands = cond::rest` >> Cases_on `rest` >> gvs[FDOM_FUPDATE_LIST] >>
          rename1 `i.inst_operands = cond::op2::rest` >> Cases_on `rest` >> gvs[FDOM_FUPDATE_LIST] >>
          rename1 `i.inst_operands = cond::op2::op3::rest` >> Cases_on `rest` >> gvs[FDOM_FUPDATE_LIST,MAP_MAP_o,combinTheory.o_DEF,pred_setTheory.SUBSET_DEF] >>
          Cases_on `op2` >> Cases_on `op3` >>
          gvs[MAP_MAP_o,combinTheory.o_DEF,FDOM_FUPDATE_LIST,pred_setTheory.SUBSET_DEF] >>
          `!c. const_eval_operand a.sl_vals cond = CL_Const c ==> const_eval_operand b.sl_vals cond = CL_Const c` by
             (rpt strip_tac >> irule trial_const_operand_refine >> qexists_tac `a.sl_vals` >> simp[]) >>
          Cases_on `const_eval_operand a.sl_vals cond` >> Cases_on `const_eval_operand b.sl_vals cond` >>
          gvs[] >> metis_tac[]) >>
      Cases_on `i.inst_opcode` >> gvs[is_terminator_def,FDOM_FUPDATE_LIST,pred_setTheory.SUBSET_DEF] >>
      metis_tac[]) >>
  BasicProvers.EVERY_CASE_TAC >> simp[]
QED

Theorem sccp_run_const_refine:
  !fn insts a b.
    EVERY (\i. i.inst_opcode <> DJMP) insts /\
    a.sl_executable = b.sl_executable /\
    FDOM b.sl_targets SUBSET FDOM a.sl_targets /\
    (!x c. const_lookup a.sl_vals x = CL_Const c ==>
           const_lookup b.sl_vals x = CL_Const c) ==>
    (FOLDL (\lat i. sccp_transfer_inst fn i lat) a insts).sl_executable =
    (FOLDL (\lat i. sccp_transfer_inst fn i lat) b insts).sl_executable /\
    FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat) b insts).sl_targets
      SUBSET
    FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat) a insts).sl_targets /\
    !x c.
      const_lookup
        (FOLDL (\lat i. sccp_transfer_inst fn i lat) a insts).sl_vals x =
        CL_Const c ==>
      const_lookup
        (FOLDL (\lat i. sccp_transfer_inst fn i lat) b insts).sl_vals x =
        CL_Const c
Proof
  gen_tac >> Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >> simp[sccp_transfer_executable] >>
  conj_tac >- (match_mp_tac trial_sccp_inst_const_refine >> simp[]) >>
  match_mp_tac trial_sccp_inst_targets_refine >> simp[]
QED

(* At the edge both runs have v among their targets (the closing JMP v),
   so neither is sccp_bottom; targets reset to empty in both, and v's PHIs
   are evaluated from the source values, which the relation covers. *)
Theorem trial_sccp_phi_const_refine[local]:
  !instrs src va vb a b.
    a.sl_executable = b.sl_executable /\ a.sl_targets = b.sl_targets /\
    (!x c. const_lookup va x = CL_Const c ==> const_lookup vb x = CL_Const c) /\
    (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) ==>
    (sccp_eval_phis_for_edge src va instrs a).sl_executable =
      (sccp_eval_phis_for_edge src vb instrs b).sl_executable /\
    (sccp_eval_phis_for_edge src va instrs a).sl_targets =
      (sccp_eval_phis_for_edge src vb instrs b).sl_targets /\
    !x c. const_lookup (sccp_eval_phis_for_edge src va instrs a).sl_vals x = CL_Const c ==>
      const_lookup (sccp_eval_phis_for_edge src vb instrs b).sl_vals x = CL_Const c
Proof
  Induct >> simp[sccp_eval_phis_for_edge_def] >> rpt gen_tac >> strip_tac >>
  PURE_REWRITE_TAC[GSYM sccp_eval_phis_for_edge_def] >>
  first_x_assum irule >> simp[] >>
  rename1 `inst.inst_opcode = PHI` >>
  Cases_on `inst.inst_opcode = PHI` >> simp[sccp_eval_phi_for_edge_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  match_mp_tac trial_const_update_refine >> simp[] >>
  rpt strip_tac >> irule trial_const_operand_refine >> qexists_tac `va` >> simp[]
QED

Theorem sccp_edge_transfer_const_refine:
  !fn u v a b.
    a.sl_executable = b.sl_executable /\
    FLOOKUP a.sl_targets v <> NONE /\ FLOOKUP b.sl_targets v <> NONE /\
    (!x c. const_lookup a.sl_vals x = CL_Const c ==>
           const_lookup b.sl_vals x = CL_Const c) ==>
    (sccp_edge_transfer fn u v a).sl_executable =
    (sccp_edge_transfer fn u v b).sl_executable /\
    (sccp_edge_transfer fn u v a).sl_targets =
    (sccp_edge_transfer fn u v b).sl_targets /\
    !x c. const_lookup (sccp_edge_transfer fn u v a).sl_vals x = CL_Const c ==>
          const_lookup (sccp_edge_transfer fn u v b).sl_vals x = CL_Const c
Proof
  rpt gen_tac >> strip_tac >> simp[sccp_edge_transfer_def] >>
  irule trial_sccp_phi_const_refine >> simp[]
QED

(* The bridge for branch_forces: a tail forcing gives the whole-block
   forcing.  bb_well_formed (from wf_function) puts each block's only
   terminator last, so the prefixes are terminator-free and DJMP-free.
   The whole run's targets are among {w} and its JNZ adds one. *)
Theorem trial_sccp_nonterm_targets:
  !xs a. EVERY (\i. ~is_terminator i.inst_opcode) xs ==>
    (FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs).sl_targets = a.sl_targets
Proof
  Induct >> simp[] >> rpt strip_tac >>
  ` (sccp_transfer_inst fn h a).sl_targets = a.sl_targets` by
    (simp[sccp_transfer_inst_def] >> BasicProvers.EVERY_CASE_TAC >> simp[]) >>
  simp[]
QED

Theorem trial_sccp_jnz_target_nonempty[local]:
  i.inst_opcode = JNZ /\ a.sl_executable /\ b.sl_executable /\
  a.sl_targets = FEMPTY /\ FDOM (sccp_transfer_inst fn i a).sl_targets <> {} ==>
  FDOM (sccp_transfer_inst fn i b).sl_targets <> {}
Proof
  strip_tac >>
  `?cond t f. i.inst_operands = [cond;Label t;Label f]` by
    (qpat_x_assum `FDOM _ <> {}` mp_tac >>
     simp[sccp_transfer_inst_def,is_terminator_def,FDOM_FUPDATE_LIST,AllCaseEqs()] >>
     Cases_on `i.inst_operands` >> simp[] >>
     rename1 `i.inst_operands = cond::rest` >> Cases_on `rest` >> simp[] >>
     rename1 `i.inst_operands = cond::op2::rest` >> Cases_on `rest` >> simp[] >>
     rename1 `i.inst_operands = cond::op2::op3::rest` >> Cases_on `rest` >> simp[] >>
     Cases_on `op2` >> Cases_on `op3` >> simp[]) >>
  simp[sccp_transfer_inst_def,is_terminator_def,FDOM_FUPDATE_LIST] >>
  Cases_on `const_eval_operand b.sl_vals cond` >> simp[] >> IF_CASES_TAC >> simp[]
QED

Theorem trial_sccp_jnz_run_singleton_refine:
  EVERY (\i. ~is_terminator i.inst_opcode) xs /\ i.inst_opcode = JNZ /\
  a.sl_executable /\ b.sl_executable /\ a.sl_targets = FEMPTY /\ b.sl_targets = FEMPTY /\
  (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) /\
  FDOM (FOLDL (\lat j. sccp_transfer_inst fn j lat) a (xs ++ [i])).sl_targets = {w} ==>
  FDOM (FOLDL (\lat j. sccp_transfer_inst fn j lat) b (xs ++ [i])).sl_targets = {w}
Proof
  strip_tac >>
  `EVERY (\j. j.inst_opcode <> DJMP) (xs ++ [i])` by
    (gvs[EVERY_MEM] >> rpt strip_tac >> first_x_assum drule >> simp[is_terminator_def]) >>
  `FDOM (FOLDL (\lat j. sccp_transfer_inst fn j lat) b (xs ++ [i])).sl_targets SUBSET {w}` by
    (mp_tac (Q.SPECL [`fn`,`xs ++ [i]`,`a`,`b`] sccp_run_const_refine) >> simp[]) >>
  qabbrev_tac `a1 = FOLDL (\lat j. sccp_transfer_inst fn j lat) a xs` >>
  qabbrev_tac `b1 = FOLDL (\lat j. sccp_transfer_inst fn j lat) b xs` >>
  `a1.sl_executable /\ b1.sl_executable /\ a1.sl_targets = FEMPTY` by
    simp[Abbr `a1`,Abbr `b1`,trial_sccp_fold_exec,trial_sccp_nonterm_targets] >>
  gvs[rich_listTheory.FOLDL_APPEND] >>
  `FDOM (sccp_transfer_inst fn i b1).sl_targets <> {}` by
    (irule trial_sccp_jnz_target_nonempty >> simp[] >> qexists_tac `a1` >> simp[]) >>
  fs[pred_setTheory.SUBSET_DEF,pred_setTheory.EXTENSION] >> metis_tac[]
QED

Theorem branch_forces_drop_tail:
  !fn u v w.
    wf_function fn /\ branch_forces T fn u v w ==> branch_forces F fn u v w
Proof
  rpt gen_tac >> strip_tac >>
  `!l bb pre tl. lookup_block l fn.fn_blocks = SOME bb /\
    bb.bb_instructions = pre ++ tl /\ tl <> [] ==>
    EVERY (\i. ~is_terminator i.inst_opcode) pre /\
    EVERY (\i. ~is_terminator i.inst_opcode) (FRONT tl)` by
    (rpt strip_tac >>
     `bb_well_formed bb` by metis_tac[lookup_block_member_label,wf_function_def] >>
     drule bb_well_formed_front_nonterminators >> simp[FRONT_APPEND_NOT_NIL]) >>
  `!tl a b. tl <> [] /\ (LAST tl).inst_opcode = JNZ /\
    EVERY (\i. ~is_terminator i.inst_opcode) (FRONT tl) /\
    a.sl_executable /\ b.sl_executable /\ a.sl_targets = FEMPTY /\ b.sl_targets = FEMPTY /\
    (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) /\
    FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat) a tl).sl_targets = {w} ==>
    FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat) b tl).sl_targets = {w}` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`xs` |-> `FRONT tl`,`i` |-> `LAST tl`] trial_sccp_jnz_run_singleton_refine) >>
     simp[APPEND_FRONT_LAST]) >>
  qpat_x_assum `branch_forces T fn u v w` mp_tac >>
  simp[branch_forces_def,LET_THM] >>
  Cases_on `u = v` >> simp[] >> strip_tac
  >- (rename1 `lookup_block _ fn.fn_blocks = SOME vb` >>
      rename1 `vb.bb_instructions = vpre ++ vtl` >>
      `EVERY (\i. ~is_terminator i.inst_opcode) vpre /\
       EVERY (\i. ~is_terminator i.inst_opcode) (FRONT vtl)` by metis_tac[] >>
      qabbrev_tac `z = sccp_bottom with sl_executable := T` >>
      qabbrev_tac `b = FOLDL (\lat i. sccp_transfer_inst fn i lat) z vpre` >>
      `z.sl_executable /\ b.sl_executable /\ z.sl_targets = FEMPTY /\ b.sl_targets = FEMPTY` by
        simp[Abbr `z`,Abbr `b`,trial_sccp_fold_exec,trial_sccp_nonterm_targets,sccp_bottom_def] >>
      `!x c. const_lookup z.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c` by
        simp[Abbr `z`,sccp_bottom_def,const_lookup_def] >>
      `FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat) b vtl).sl_targets = {w}` by
        (qpat_x_assum `!tl a b. tl <> [] /\ _ ==> _`
           (qspecl_then [`vtl`,`z`,`b`] mp_tac) >> simp[]) >>
      fs[Abbr `b`,LAST_APPEND_NOT_NIL,FOLDL_APPEND]) >>
  rename1 `lookup_block v fn.fn_blocks = SOME vb` >>
  rename1 `lookup_block u fn.fn_blocks = SOME ub` >>
  rename1 `ub.bb_instructions = upre ++ utl` >>
  `EVERY (\i. ~is_terminator i.inst_opcode) upre /\
   EVERY (\i. ~is_terminator i.inst_opcode) (FRONT utl)` by metis_tac[] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT vb.bb_instructions)` by
    metis_tac[lookup_block_member_label,wf_function_def,bb_well_formed_front_nonterminators] >>
  `EVERY (\i. i.inst_opcode <> DJMP) utl` by
    (qsuff_tac `EVERY (\i. i.inst_opcode <> DJMP) (FRONT utl ++ [LAST utl])`
     >- metis_tac[APPEND_FRONT_LAST] >>
     simp[] >> fs[EVERY_MEM] >> metis_tac[is_terminator_def]) >>
  qabbrev_tac `z = sccp_bottom with sl_executable := T` >>
  qabbrev_tac `p = FOLDL (\lat i. sccp_transfer_inst fn i lat) z upre` >>
  `z.sl_executable /\ p.sl_executable /\ z.sl_targets = FEMPTY /\ p.sl_targets = FEMPTY` by
    simp[Abbr `z`,Abbr `p`,trial_sccp_fold_exec,trial_sccp_nonterm_targets,sccp_bottom_def] >>
  qabbrev_tac `a = FOLDL (\lat i. sccp_transfer_inst fn i lat) z utl` >>
  qabbrev_tac `b = FOLDL (\lat i. sccp_transfer_inst fn i lat) p utl` >>
  `a.sl_executable /\ b.sl_executable /\
   (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c)` by
    (simp[Abbr `a`,Abbr `b`,trial_sccp_fold_exec] >>
     mp_tac (Q.SPECL [`fn`,`utl`,`z`,`p`] sccp_run_const_refine) >>
     simp[Abbr `z`,sccp_bottom_def,const_lookup_def]) >>
  `FLOOKUP a.sl_targets v <> NONE /\ FLOOKUP b.sl_targets v <> NONE` by
    (simp[Abbr `a`,Abbr `b`] >> metis_tac[trial_sccp_jmp_run]) >>
  qabbrev_tac `a1 = sccp_edge_transfer fn u v a` >>
  qabbrev_tac `b1 = sccp_edge_transfer fn u v b` >>
  `a1.sl_executable /\ b1.sl_executable /\ a1.sl_targets = FEMPTY /\ b1.sl_targets = FEMPTY` by
    simp[Abbr `a1`,Abbr `b1`,sccp_edge_transfer_def,m2v_ao_walk_phi_fields] >>
  `!x c. const_lookup a1.sl_vals x = CL_Const c ==> const_lookup b1.sl_vals x = CL_Const c` by
    (mp_tac (Q.SPECL [`fn`,`u`,`v`,`a`,`b`] sccp_edge_transfer_const_refine) >>
     simp[Abbr `a1`,Abbr `b1`]) >>
  `FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat) b1 vb.bb_instructions).sl_targets = {w}` by
    (qpat_x_assum `!tl a b. tl <> [] /\ _ ==> _`
       (qspecl_then [`vb.bb_instructions`,`a1`,`b1`] mp_tac) >> simp[]) >>
  fs[LAST_APPEND_NOT_NIL,Abbr `b1`,Abbr `b`,Abbr `p`,FOLDL_APPEND]
QED

(* The bridge for the witness: drop the index conjuncts, then
   branch_forces_drop_tail. *)
Theorem m2v_add_witness_drop_index:
  !k fn ao path j.
    wf_function fn /\ m2v_add_witness k fn ao path (SOME j) ==>
    m2v_add_witness k fn ao path NONE
Proof
  rpt gen_tac >> Cases_on `k <= 5` >>
  simp[m2v_add_witness_def] >> metis_tac[branch_forces_drop_tail]
QED

(* Row 0: the pre-walk line gives the walk line.  The guard's MSTORE arm,
   the MLOAD and RETURN reads and both write classes are sub-cases of the
   pre-walk ones; the witness by m2v_add_witness_drop_index. *)
Theorem m2v_store_line_pre_walk_row_zero:
  !C.
    EVERY wf_function C.ctx_functions /\ m2v_store_line_pre_walk C ==>
    EVERY (m2v_store_line 0) C.ctx_functions
Proof
  simp[m2v_store_line_pre_walk_def,m2v_store_line_pre_walk_at_def,
       EVERY_MEM] >>
  rpt strip_tac >>
  rename1 `MEM fn C.ctx_functions` >>
  `wf_function fn` by metis_tac[] >>
  `m2v_store_line_ctx
     (\nm. {k | ~rma_is_readonly (readonly_mem_analyze C) nm k}) C fn`
    by metis_tac[] >>
  fs[m2v_store_line_ctx_def,m2v_store_line_def] >>
  rpt strip_tac >>
  `m2v_ctx_guard
     (\nm. {k | ~rma_is_readonly (readonly_mem_analyze C) nm k}) C fn ao`
    by metis_tac[m2v_ctx_guard_def] >>
  `m2v_ctx_read C fn ao (EL j bb.bb_instructions)`
    by metis_tac[m2v_ctx_read_def] >>
  `(?q w_inst. fn_path_inst_before fn path j q w_inst /\
                m2v_ctx_write C fn ao w_inst) \/
   m2v_add_witness 0 fn ao path (SOME j)` by metis_tac[] >>
  `!i. m2v_ctx_write C fn ao i ==> m2v_line_write 0 fn ao i` by
    (simp[m2v_ctx_write_def,m2v_line_write_def] >> metis_tac[EL_MEM]) >>
  metis_tac[m2v_add_witness_drop_index]
QED

(* ----- Row-0 lowering obligation 2 ------------------------------------ *)

(* A lowered function's declared return type is memory-returned (no stack
   results) with n bytes: g is the internal function key's label, as
   package_internal_fn_unit names it, and build_func_info_mods and
   type_mem_bytes are read over the struct map the unit's compile
   environment uses. *)
Definition m2v_ret_mem_bytes_def:
  m2v_ret_mem_bytes mods is_ctor (g : ir_function) n <=>
    ?src fname arg_tys.
      g.fn_name =
        internal_fn_label
          (build_func_ids_mods 0 mods (nsid_to_string (src,fname)))
          (nsid_to_string (src,fname)) arg_tys is_ctor /\
      build_func_return_type_mods mods (nsid_to_string (src,fname)) <> NoneT /\
      FST (build_func_info_mods
             (get_struct_fields (make_struct_fields_map_mods mods)) mods
             (nsid_to_string (src,fname))) = 0 /\
      type_mem_bytes (get_struct_fields (make_struct_fields_map_mods mods))
        (build_func_return_type_mods mods (nsid_to_string (src,fname))) = n
End

(* Lowering side (i): a lowered function whose declared return type is
   memory-returned with exactly 32 bytes satisfies the callee line, on its
   first user parameter. *)
Theorem m2v_callee_ret_line_lowering:
  !deploy layouts target mods art exps rp rbc unit g.
    check_contract deploy layouts target mods = SOME art /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    MEM g unit.cu_context.ctx_functions /\
    m2v_ret_mem_bytes mods deploy g 32 ==>
    ?p. fn_user_param_insts g <> [] /\
        (HD (fn_user_param_insts g)).inst_outputs = [p] /\
        m2v_callee_ret_line unit.cu_context g p
Proof
  cheat
QED

(* Lowering side (ii): the allocation an INVOKE passes as return buffer has
   the callee's declared return type's size (compile_call allocates it by
   compile_alloc_buffer of the func_info's return-buffer size, which
   intcall_return_buf_size_mods ties to the return type). *)
Theorem m2v_ret_buf_size_lowering:
  !deploy layouts target mods art exps rp rbc unit fn a ao n i v g.
    check_contract deploy layouts target mods = SOME art /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    MEM fn unit.cu_context.ctx_functions /\ MEM a (fn_insts fn) /\
    a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit n] /\
    MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
    1 < LENGTH i.inst_operands /\ EL 1 i.inst_operands = Var v /\
    m2v_addr_member 0 fn ao v /\
    icf_invoke_has_ret_buf (icf_fn_meta_of unit.cu_context)
      unit.cu_context.ctx_functions i /\
    MEM g unit.cu_context.ctx_functions /\
    HD i.inst_operands = Label g.fn_name ==>
    m2v_ret_mem_bytes mods deploy g (w2n n)
Proof
  cheat
QED

(* The store-line part of obligation 2: every lowered function satisfies
   the pre-walk line in the lowered context. *)
Theorem m2v_store_line_ctx_lowering:
  !deploy layouts target mods art exps rp rbc unit.
    check_contract deploy layouts target mods = SOME art /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    EVERY (m2v_store_line_ctx ^(mutable_w ``unit.cu_context``) unit.cu_context) unit.cu_context.ctx_functions
Proof
  cheat
QED

(* The lowering output satisfies the pre-walk line: the store-line part by
   m2v_store_line_ctx_lowering; the callee part at a guarded INVOKE by
   m2v_ret_buf_size_lowering (w2n 32w = 32) and m2v_callee_ret_line_lowering. *)
Theorem m2v_store_line_pre_walk_lowering:
  !deploy layouts target mods art exps rp rbc unit.
    check_contract deploy layouts target mods = SOME art /\
    exports_ok layouts target mods exps /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    m2v_store_line_pre_walk unit.cu_context
Proof
  cheat
QED

(* ----- P1 (and W1): SimplifyCFG steps, witness carry ------------------ *)

(* Merge of b into a.  The input path puts b after every a the output path
   passes, and after a last one too when the read is in b's part; the read
   index shifts back by |FRONT a| then.  Cases: v merged into u (u <> v
   becomes u = v on the merged block, the runs equal because b has no PHI
   and targets reset at the edge); a block merged in front of u, behind w_bb
   or behind the on-path w_bb (the window keeps its instructions); an
   equal-target JNZ [c; b; b] in a (bb_succs dedups, so a merges with b):
   a forced w_bb = b lands in the merged block, which the output path
   passes, and the head conjunct gives the window.  jo = NONE is W1's
   case.
   Hypotheses added after the provability read, with their suppliers:
   - HD path is g's entry: the obligated path of the line read at the
     output (m2v_store_line, m2v_store_line_ctx, m2v_callee_ret_line all
     ask it), at P1 and W1.
   - f has no PHI: at W1 the no-PHI leaf of row zero, the premise
     m2v_store_line_simplify_cfg_carry already takes; at P1,
     o1_source_unit_ok_at ShapeO2 of the lowered unit (raw_opcode_ok
     excludes PHI, as o1_source_unit_label_refs_no_phi unpacks it); from
     step to step inside SimplifyCFG, scfg_merge_pair_no_phi and
     try_bypass_no_phi. *)
Theorem trial_replace_lookup_self[local]:
  !bbs bb l. ALL_DISTINCT (MAP (\b. b.bb_label) bbs) /\
    lookup_block l bbs = SOME bb ==> replace_block l bb bbs = bbs
Proof
  rpt strip_tac >> drule lookup_block_member_label >> strip_tac >>
  simp[replace_block_def] >>
  GEN_REWRITE_TAC RAND_CONV empty_rewrites [GSYM MAP_ID] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[] >>
  `lookup_block l bbs = SOME x` by simp[venomExecPropsTheory.MEM_lookup_block] >> gvs[]
QED

Theorem trial_no_phi_relabel_identity[local]:
  !succs bbs. ALL_DISTINCT (MAP (\b. b.bb_label) bbs) /\
    EVERY no_phis bbs ==>
    update_succ_phi_labels old new bbs succs = bbs
Proof
  Induct >> simp[update_succ_phi_labels_def] >> rpt strip_tac >>
  qpat_x_assum `!bbs. _` (assume_tac o SIMP_RULE std_ss [update_succ_phi_labels_def,LET_THM]) >>
  Cases_on `lookup_block h bbs` >> simp[] >>
  rename1 `lookup_block h bbs = SOME bb` >>
  `no_phis bb` by metis_tac[lookup_block_member_label,EVERY_MEM] >>
  `MAP (\i. if i.inst_opcode <> PHI then i else subst_label_inst old new i)
     bb.bb_instructions = bb.bb_instructions` by
    (GEN_REWRITE_TAC RAND_CONV empty_rewrites [GSYM MAP_ID] >>
     irule MAP_CONG >> fs[no_phis_def,EVERY_MEM]) >>
  simp[] >> drule_all trial_replace_lookup_self >> simp[]
QED

Theorem trial_merge_no_phi_blocks[local]:
  wf_function f /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) ==>
  g.fn_blocks = replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks)
Proof
  strip_tac >> simp[] >> irule trial_no_phi_relabel_identity >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)` by fs[wf_function_def,fn_labels_def] >>
  conj_tac
  >- (simp[replace_block_def,remove_block_def,MAP_MAP_o,combinTheory.o_DEF,merge_blocks_def] >>
      `MAP (\bb. if bb.bb_label = a.bb_label then a.bb_label else bb.bb_label)
         (FILTER (\bb. bb.bb_label <> b.bb_label) f.fn_blocks) =
       MAP (\bb. bb.bb_label) (FILTER (\bb. bb.bb_label <> b.bb_label) f.fn_blocks)` by
        (irule MAP_CONG >> simp[] >> rpt strip_tac >> IF_CASES_TAC >> simp[]) >>
      simp[] >> metis_tac[ALL_DISTINCT_remove_block,remove_block_def]) >>
  `EVERY (\bb. EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions) f.fn_blocks` by
    (fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  `EVERY (\bb. EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions)
     (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))` by
    (irule chain_merge_base_every_inst >> simp[]) >>
  fs[EVERY_MEM,no_phis_def] >> metis_tac[]
QED

Theorem trial_merge_nonterminators[local]:
  wf_function f /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  g.fn_blocks = replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks) ==>
  PERM (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g))
       (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f))
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks) /\ a.bb_label <> b.bb_label /\ bb_well_formed a` by
    (fs[wf_function_def,fn_labels_def,can_merge_blocks_def] >> metis_tac[]) >>
  drule_all chain_merge_base_perm >> strip_tac >>
  drule_all blocks_extract_pair_perm >> strip_tac >>
  qabbrev_tac `rs = remove_block b.bb_label (remove_block a.bb_label f.fn_blocks)` >>
  `PERM (fn_insts g) (fn_insts_blocks (merge_blocks a b :: rs)) /\
   PERM (fn_insts f) (fn_insts_blocks (a :: b :: rs))` by
    (ASM_REWRITE_TAC[fn_insts_def,venomFnInstsProofsTheory.fn_insts_blocks_flat] >>
     conj_tac >> irule PERM_FLAT >> irule PERM_MAP >> metis_tac[PERM_SYM]) >>
  imp_res_tac PERM_FILTER >>
  `FILTER (\i. ~is_terminator i.inst_opcode) (FRONT a.bb_instructions) =
   FILTER (\i. ~is_terminator i.inst_opcode) a.bb_instructions` by
    (`a.bb_instructions <> [] /\ is_terminator (LAST a.bb_instructions).inst_opcode` by fs[bb_well_formed_def] >>
     `a.bb_instructions = FRONT a.bb_instructions ++ [LAST a.bb_instructions]` by simp[APPEND_FRONT_LAST] >>
     qpat_x_assum `a.bb_instructions = FRONT _ ++ _` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp[FILTER_APPEND]) >>
  `FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts_blocks (merge_blocks a b :: rs)) =
   FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts_blocks (a :: b :: rs))` by
    simp[fn_insts_blocks_def,merge_blocks_def,FILTER_APPEND] >>
  metis_tac[PERM_TRANS,PERM_SYM]
QED

Theorem trial_nonterm_write_member:
  fn_inst_wf f /\ fn_inst_wf g /\
  PERM (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g))
       (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)) ==>
  !k a v. m2v_write_member k f a v ==> m2v_write_member k g a v
Proof
  strip_tac >>
  `!i. MEM i (fn_insts f) /\ ~is_terminator i.inst_opcode ==> MEM i (fn_insts g)` by
    (drule PERM_MEM_EQ >> simp[MEM_FILTER] >> metis_tac[]) >>
  `!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)) =
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g))` by
    (gen_tac >>
     `!fn. fn_inst_wf fn ==> FILTER (\i. MEM v i.inst_outputs) (fn_insts fn) =
       FILTER (\i. MEM v i.inst_outputs) (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts fn))` by
       (rpt strip_tac >> simp[FILTER_FILTER,FILTER_EQ] >>
        rpt strip_tac >> rename1 `MEM x (fn_insts fn)` >> Cases_on `is_terminator x.inst_opcode` >> simp[] >>
        `inst_wf x` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
        fs[terminator_no_outputs]) >>
     metis_tac[PERM_FILTER,PERM_LENGTH]) >>
  ntac 2 gen_tac >> ho_match_mp_tac m2v_write_member_ind >> rpt conj_tac >> rpt strip_tac
  >- (irule (cj 1 m2v_write_member_rules) >> metis_tac[])
  >- (irule (cj 2 m2v_write_member_rules) >> simp[] >> metis_tac[is_terminator_def]) >>
  irule (cj 3 m2v_write_member_rules) >> simp[] >> metis_tac[is_terminator_def]
QED

Theorem trial_transfer_fn_independent[local]:
  sccp_transfer_inst f = sccp_transfer_inst g
Proof
  simp[FUN_EQ_THM,sccp_transfer_inst_def]
QED

Theorem trial_sccp_edge_no_phi[local]:
  !xs. EVERY (\i. i.inst_opcode <> PHI) xs ==>
       !src vals lat. sccp_eval_phis_for_edge src vals xs lat = lat
Proof
  Induct >> simp[sccp_eval_phis_for_edge_def] >>
  fs[sccp_eval_phis_for_edge_def]
QED

Theorem trial_sccp_concat_jmp[local]:
  EVERY (\i. ~is_terminator i.inst_opcode) xs /\
  j.inst_opcode = JMP /\ j.inst_operands = [Label v] /\
  lookup_block v fn.fn_blocks = SOME vb /\
  EVERY (\i. i.inst_opcode <> PHI) vb.bb_instructions ==>
  FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_edge_transfer fn u v
      (FOLDL (\lat i. sccp_transfer_inst fn i lat)
         (sccp_bottom with sl_executable := T) (xs ++ [j]))) vb.bb_instructions =
  FOLDL (\lat i. sccp_transfer_inst fn i lat)
         (sccp_bottom with sl_executable := T) (xs ++ vb.bb_instructions)
Proof
  strip_tac >> simp[FOLDL_APPEND] >>
  qabbrev_tac `a = FOLDL (\lat i. sccp_transfer_inst fn i lat)
                       (sccp_bottom with sl_executable := T) xs` >>
  `a.sl_executable /\ a.sl_targets = FEMPTY` by
    simp[Abbr `a`,trial_sccp_fold_exec,trial_sccp_nonterm_targets,sccp_bottom_def] >>
  `sccp_edge_transfer fn u v (sccp_transfer_inst fn j a) = a` by
    (simp[sccp_transfer_inst_def,sccp_edge_transfer_def,is_terminator_def,
          FUPDATE_LIST_THM,FLOOKUP_UPDATE,trial_sccp_edge_no_phi] >> simp[sccp_lattice_component_equality]) >> simp[]
QED

Theorem trial_sccp_prepend_nonterms[local]:
  EVERY (\i. ~is_terminator i.inst_opcode) pre /\
  EVERY (\i. ~is_terminator i.inst_opcode) xs /\ j.inst_opcode = JNZ /\
  FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (xs ++ [j])).sl_targets = {w} ==>
  FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (pre ++ xs ++ [j])).sl_targets = {w}
Proof
  strip_tac >> simp[GSYM APPEND_ASSOC,FOLDL_APPEND] >>
  qmatch_goalsub_abbrev_tac `FOLDL _ a xs` >>
  `a.sl_executable /\ a.sl_targets = FEMPTY` by
    simp[Abbr `a`,trial_sccp_fold_exec,trial_sccp_nonterm_targets,sccp_bottom_def] >>
  mp_tac (Q.SPECL [`xs`,`j`,`sccp_bottom with sl_executable := T`,`a`,`fn`,`w`]
    (Q.GENL [`xs`,`i`,`a`,`b`,`fn`,`w`] (SPEC_ALL trial_sccp_jnz_run_singleton_refine))) >>
  simp[FOLDL_APPEND,sccp_bottom_def,const_lookup_def]
QED

Theorem trial_branch_no_phi_run:
  wf_function fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
  (branch_forces tl fn u v w <=>
    ?vb vpre vtl xs.
      lookup_block v fn.fn_blocks = SOME vb /\
      vb.bb_instructions = vpre ++ vtl /\ vtl <> [] /\
      (LAST vtl).inst_opcode = JNZ /\
      (if tl then EVERY (\i. i.inst_opcode <> INVOKE) vtl else vpre = []) /\
      (if u = v then xs = vtl else
        vpre = [] /\
        ?ub upre utl. lookup_block u fn.fn_blocks = SOME ub /\
          ub.bb_instructions = upre ++ utl /\ utl <> [] /\
          (LAST utl).inst_opcode = JMP /\ (LAST utl).inst_operands = [Label v] /\
          (if tl then EVERY (\i. i.inst_opcode <> INVOKE) utl else upre = []) /\
          xs = FRONT utl ++ vtl) /\
      FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat)
        (sccp_bottom with sl_executable := T) xs).sl_targets = {w})
Proof
  strip_tac >> simp[branch_forces_def] >> Cases_on `u = v` >> simp[] >>
  `!ub upre utl vb. lookup_block u fn.fn_blocks = SOME ub /\
     ub.bb_instructions = upre ++ utl /\ utl <> [] /\
     (LAST utl).inst_opcode = JMP /\ (LAST utl).inst_operands = [Label v] /\
     lookup_block v fn.fn_blocks = SOME vb ==>
     FOLDL (\lat i. sccp_transfer_inst fn i lat)
       (sccp_edge_transfer fn u v
        (FOLDL (\lat i. sccp_transfer_inst fn i lat)
           (sccp_bottom with sl_executable := T) utl)) vb.bb_instructions =
     FOLDL (\lat i. sccp_transfer_inst fn i lat)
       (sccp_bottom with sl_executable := T) (FRONT utl ++ vb.bb_instructions)` by
    (rpt strip_tac >>
     `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT utl)` by
       (`bb_well_formed ub` by metis_tac[lookup_block_member_label,wf_function_def] >>
        drule bb_well_formed_front_nonterminators >> simp[FRONT_APPEND_NOT_NIL]) >>
     `EVERY (\i. i.inst_opcode <> PHI) vb.bb_instructions` by
       (fs[EVERY_MEM] >> metis_tac[lookup_block_member_label,MEM_fn_insts]) >>
     mp_tac (Q.SPECL [`FRONT utl`,`LAST utl`,`v`,`fn`,`vb`,`u`]
       (Q.GENL [`xs`,`j`,`v`,`fn`,`vb`,`u`] (SPEC_ALL trial_sccp_concat_jmp))) >>
     simp[APPEND_FRONT_LAST]) >>
  eq_tac >> rpt strip_tac >>
  metis_tac[]
QED

Theorem trial_merge_block_lookup[local]:
  a.bb_label <> b.bb_label /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  g.fn_blocks = replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks) ==>
  !l. lookup_block l g.fn_blocks =
    if l = b.bb_label then NONE else if l = a.bb_label then SOME (merge_blocks a b)
    else lookup_block l f.fn_blocks
Proof
  strip_tac >> simp[scfg_chain_body_lookup]
QED

Theorem trial_merge_nophi_wf[local]:
  wf_function f /\ fn_inst_wf f /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) ==>
  wf_function g /\ fn_inst_wf g /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts g)
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  rpt conj_tac
  >- (simp[] >> irule chain_merge_wf >> simp[])
  >- (simp[] >> irule chain_merge_fn_inst_wf >> simp[]) >>
  `EVERY no_phis f.fn_blocks` by
    (fs[EVERY_MEM,no_phis_def] >> metis_tac[MEM_fn_insts]) >>
  `EVERY no_phis g.fn_blocks` by (simp[] >> irule chain_merge_no_phi >> metis_tac[]) >>
  fs[EVERY_MEM,no_phis_def] >> metis_tac[fn_insts_mem_block]
QED

Theorem trial_suffix_front_nonterm[local]:
  wf_function fn /\ lookup_block l fn.fn_blocks = SOME bb /\
  bb.bb_instructions = pre ++ tl /\ tl <> [] ==>
  EVERY (\i. ~is_terminator i.inst_opcode) (FRONT tl)
Proof
  strip_tac >> `bb_well_formed bb` by metis_tac[lookup_block_member_label,wf_function_def] >>
  drule bb_well_formed_front_nonterminators >> simp[FRONT_APPEND_NOT_NIL]
QED

Theorem trial_jnz_run_targets[local]:
  xs <> [] /\ (LAST xs).inst_opcode = JNZ /\ inst_wf (LAST xs) /\
  EVERY (\i. ~is_terminator i.inst_opcode) (FRONT xs) /\
  FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) xs).sl_targets = {w} ==>
  MEM w (get_successors (LAST xs))
Proof
  strip_tac >> qabbrev_tac `i = LAST xs` >>
  `xs = FRONT xs ++ [i]` by simp[Abbr `i`,APPEND_FRONT_LAST] >>
  qpat_x_assum `FDOM _ = {w}` mp_tac >>
  qpat_x_assum `xs = FRONT xs ++ [i]` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[FOLDL_APPEND] >>
  qabbrev_tac `a = FOLDL (\lat j. sccp_transfer_inst fn j lat)
                  (sccp_bottom with sl_executable := T) (FRONT xs)` >>
  `a.sl_executable /\ a.sl_targets = FEMPTY` by
    simp[Abbr `a`,trial_sccp_fold_exec,trial_sccp_nonterm_targets,sccp_bottom_def] >>
  `?cond t f. i.inst_operands = [cond; Label t; Label f]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def] >> metis_tac[]) >>
  simp[sccp_transfer_inst_def,is_terminator_def,get_successors_def,FDOM_FUPDATE_LIST,
       get_label_def] >>
  Cases_on `const_eval_operand a.sl_vals cond` >> simp[] >> rpt strip_tac >>
  Cases_on `cond` >> gvs[get_label_def,pred_setTheory.EXTENSION] >> metis_tac[]
QED

Theorem trial_bb_succs_mem[local]:
  bb.bb_instructions <> [] ==>
  (MEM w (bb_succs bb) <=> MEM w (get_successors (LAST bb.bb_instructions)))
Proof
  Cases_on `bb.bb_instructions` >> simp[bb_succs_def]
QED

Theorem trial_branch_forces_edges:
  wf_function fn /\ fn_inst_wf fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  branch_forces tl fn u v w ==>
  fn_cfg_edge fn v w /\ (u <> v ==> fn_cfg_edge fn u v)
Proof
  strip_tac >>
  drule_all (iffLR trial_branch_no_phi_run) >> strip_tac >>
  `vb.bb_label = v /\ MEM vb fn.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `LAST vb.bb_instructions = LAST vtl` by simp[LAST_APPEND_NOT_NIL] >>
  `inst_wf (LAST vtl)` by
    (fs[fn_inst_wf_def] >> metis_tac[LAST_MEM,MEM_APPEND]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT vtl)` by metis_tac[trial_suffix_front_nonterm] >>
  Cases_on `u = v` >> gvs[]
  >- (`MEM w (get_successors (LAST vtl))` by metis_tac[trial_jnz_run_targets] >>
      simp[fn_cfg_edge_def] >> qexists `vb` >> simp[trial_bb_succs_mem,LAST_APPEND_NOT_NIL]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT utl)` by metis_tac[trial_suffix_front_nonterm] >>
  `MEM w (get_successors (LAST vb.bb_instructions))` by
    (mp_tac (Q.INST [`xs` |-> `FRONT utl ++ vb.bb_instructions`,`fn` |-> `fn`,`w` |-> `w`] trial_jnz_run_targets) >>
     simp[FRONT_APPEND_NOT_NIL,LAST_APPEND_NOT_NIL]) >>
  `MEM ub fn.fn_blocks /\ ub.bb_label = u` by metis_tac[lookup_block_member_label] >>
  simp[fn_cfg_edge_def] >> conj_tac
  >- (qexists `vb` >> simp[trial_bb_succs_mem,LAST_APPEND_NOT_NIL]) >>
  qexists `ub` >> simp[trial_bb_succs_mem,LAST_APPEND_NOT_NIL,get_successors_def,is_terminator_def,get_label_def]
QED

Theorem trial_prepend_forces[local]:
  EVERY (\i. ~is_terminator i.inst_opcode) pre /\
  xs <> [] /\ EVERY (\i. ~is_terminator i.inst_opcode) (FRONT xs) /\ (LAST xs).inst_opcode = JNZ /\
  FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) xs).sl_targets = {w} ==>
  FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (pre ++ xs)).sl_targets = {w}
Proof
  strip_tac >>
  mp_tac (Q.INST [`xs` |-> `FRONT xs`,`j` |-> `LAST xs`] trial_sccp_prepend_nonterms) >>
  `pre ++ FRONT xs ++ [LAST xs] = pre ++ xs` by
    (PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >> AP_TERM_TAC >> simp[APPEND_FRONT_LAST]) >>
  simp[APPEND_FRONT_LAST]
QED

Theorem trial_merge_edge_constraints[local]:
  ALL_DISTINCT (fn_labels f) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a ==>
  (!l. fn_cfg_edge f a.bb_label l ==> l = b.bb_label) /\
  (!l. fn_cfg_edge f l b.bb_label ==> l = a.bb_label)
Proof
  strip_tac >> simp[fn_cfg_edge_def] >> rpt strip_tac
  >- (`lookup_block a.bb_label f.fn_blocks = SOME bb` by
        metis_tac[fn_labels_def,venomExecPropsTheory.MEM_lookup_block] >>
      gvs[can_merge_blocks_def]) >>
  metis_tac[scfg_merge_incoming]
QED

Theorem trial_merge_branch_transport[local]:
  wf_function f /\ fn_inst_wf f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  wf_function g /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts g) /\
  can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  g.fn_blocks = replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks) /\
  branch_forces tl f u v w /\ v <> a.bb_label ==>
  branch_forces tl g (if u = b.bb_label then a.bb_label else u)
    (if v = b.bb_label then a.bb_label else v) w
Proof
  strip_tac >>
  `a.bb_label <> b.bb_label` by metis_tac[can_merge_blocks_distinct] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT a.bb_instructions)` by
    metis_tac[wf_function_def,lookup_block_member_label,bb_well_formed_front_nonterminators] >>
  drule_all trial_merge_block_lookup >> strip_tac >>
  `u <> v ==> fn_cfg_edge f u v` by metis_tac[trial_branch_forces_edges] >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  drule_all trial_merge_edge_constraints >> strip_tac >>
  drule_all (iffLR trial_branch_no_phi_run) >> strip_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT vtl)` by metis_tac[trial_suffix_front_nonterm] >>
  `!xs lat. FOLDL (\lat i. sccp_transfer_inst g i lat) lat xs =
             FOLDL (\lat i. sccp_transfer_inst f i lat) lat xs` by
    (mp_tac (Q.INST [`f` |-> `g`,`g` |-> `f`] trial_transfer_fn_independent) >> simp[FUN_EQ_THM]) >>
  simp[trial_branch_no_phi_run] >>
  Cases_on `u = v` >> gvs[]
  >- (Cases_on `u = b.bb_label` >> gvs[]
      >- (Cases_on `tl` >> gvs[]
          >- (qexistsl [`FRONT a.bb_instructions ++ vpre`,`vtl`] >>
              simp[merge_blocks_def,APPEND_ASSOC]) >>
          simp[merge_blocks_def,LAST_APPEND_NOT_NIL] >>
          irule trial_prepend_forces >> simp[]) >>
      metis_tac[]) >>
  Cases_on `v = b.bb_label` >> gvs[]
  >- (`u = a.bb_label` by metis_tac[] >> gvs[] >>
      qexistsl [`upre`,`FRONT utl ++ b.bb_instructions`] >>
      simp[merge_blocks_def,LAST_APPEND_NOT_NIL,EVERY_APPEND] >>
      `FRONT a.bb_instructions = upre ++ FRONT utl` by simp[FRONT_APPEND_NOT_NIL] >>
      simp[APPEND_ASSOC] >> Cases_on `tl` >> gvs[] >>
      fs[EVERY_MEM] >> metis_tac[MEM_FRONT_NOT_NIL]) >>
  `u <> a.bb_label` by metis_tac[] >>
  Cases_on `u = b.bb_label` >> gvs[]
  >- (Cases_on `tl` >> gvs[]
      >- (qexists `FRONT utl ++ vb.bb_instructions` >> simp[] >>
          qexistsl [`FRONT a.bb_instructions ++ upre`,`utl`] >> simp[merge_blocks_def,APPEND_ASSOC]) >>
      simp[merge_blocks_def,LAST_APPEND_NOT_NIL,FRONT_APPEND_NOT_NIL] >>
      `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT b.bb_instructions)` by
        metis_tac[wf_function_def,lookup_block_member_label,bb_well_formed_front_nonterminators] >>
      `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT (FRONT b.bb_instructions ++ vb.bb_instructions))` by
        simp[FRONT_APPEND_NOT_NIL] >>
      PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >> irule trial_prepend_forces >> simp[LAST_APPEND_NOT_NIL]) >>
  metis_tac[]
QED

Theorem trial_branch_occurrence_cons[local]:
  (?n. n < LENGTH (h::t) - 1 /\
       (R (EL n (h::t)) (EL n (h::t)) \/
        0 < n /\ R (EL (n-1) (h::t)) (EL n (h::t)))) <=>
  (t <> [] /\ R h h) \/ (1 < LENGTH t /\ R h (HD t)) \/
  (?n. n < LENGTH t - 1 /\
       (R (EL n t) (EL n t) \/ 0 < n /\ R (EL (n-1) t) (EL n t)))
Proof
  eq_tac
  >- (disch_then (qx_choose_then `n` strip_assume_tac) >> Cases_on `n` >> gvs[]
      >- (Cases_on `t` >> gvs[])
      >- (disj2_tac >> disj2_tac >> qexists `n'` >> simp[] >> decide_tac) >>
      Cases_on `n'` >> gvs[] >> disj2_tac >> disj2_tac >> qexists `SUC n` >> simp[] >> decide_tac) >>
  strip_tac
  >- (qexists `0` >> Cases_on `t` >> gvs[])
  >- (qexists `1` >> Cases_on `t` >> gvs[]) >>
  qexists `SUC n` >> simp[] >> Cases_on `n` >> gvs[] >> decide_tac
QED

Theorem trial_expanded_path_head[local]:
  !p l. (FLAT (MAP (\x. if x = al then [al;bl] else [x]) p) ++
     (if split then [l;bl] else [l])) <> [] /\
  HD (FLAT (MAP (\x. if x = al then [al;bl] else [x]) p) ++
     (if split then [l;bl] else [l])) = HD (p ++ [l])
Proof
  Induct >- (simp[] >> Cases_on `split` >> simp[]) >>
  rpt gen_tac >> Cases_on `h = al` >> gvs[]
QED

Theorem trial_expanded_branch_occurrence[local]:
  al <> bl /\ (!u v. R u v ==> v <> al /\
    (u = al /\ u <> v ==> v = bl) /\
    (v = bl /\ u <> v ==> u = al) /\
    Rout (if u = bl then al else u) (if v = bl then al else v)) ==>
  !p l split xp yp.
    xp = FLAT (MAP (\x. if x = al then [al;bl] else [x]) p) ++
         (if split then [l;bl] else [l]) /\ yp = p ++ [l] /\
    ~MEM bl yp /\ (split ==> l = al) /\
    (?n. n < LENGTH xp - 1 /\
       (R (EL n xp) (EL n xp) \/ 0 < n /\ R (EL (n-1) xp) (EL n xp))) ==>
    ?n. n < LENGTH yp - 1 /\
        (Rout (EL n yp) (EL n yp) \/ 0 < n /\ Rout (EL (n-1) yp) (EL n yp))
Proof
  strip_tac >> Induct
  >- (rpt gen_tac >> Cases_on `split` >> simp[trial_branch_occurrence_cons] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `xt = FLAT (MAP (\x. if x = al then [al;bl] else [x]) p) ++
     (if split then [l;bl] else [l])` >>
  qabbrev_tac `yt = p ++ [l]` >>
  `xp = if h = al then al::bl::xt else h::xt` by (simp[Abbr `xt`] >> IF_CASES_TAC >> simp[]) >>
  `yp = h::yt` by simp[Abbr `yt`] >>
  `xt <> [] /\ HD xt = HD yt` by simp[Abbr `xt`,Abbr `yt`,trial_expanded_path_head] >>
  `yt <> []` by simp[Abbr `yt`] >>
  `~MEM bl yt /\ h <> bl` by fs[] >>
  `HD yt <> bl` by metis_tac[HEAD_MEM] >>
  `1 < LENGTH xt /\ ~(1 < LENGTH yt) ==> HD yt = al` by
    (simp[Abbr `xt`,Abbr `yt`] >> Cases_on `p` >> simp[] >> Cases_on `split` >> simp[] >> metis_tac[]) >>
  `(?n. n < LENGTH xt - 1 /\
     (R (EL n xt) (EL n xt) \/ 0 < n /\ R (EL (n-1) xt) (EL n xt))) ==>
   ?n. n < LENGTH yt - 1 /\
     (Rout (EL n yt) (EL n yt) \/ 0 < n /\ Rout (EL (n-1) yt) (EL n yt))` by
    (first_x_assum (qspecl_then [`l`,`split`,`xt`,`yt`] mp_tac) >> simp[]) >>
  qpat_x_assum `!l split xp yp. _` kall_tac >>
  qpat_x_assum `xp = FLAT _ ++ _` kall_tac >>
  qpat_x_assum `yp = h::p ++ [l]` kall_tac >>
  qpat_x_assum `xp = _` SUBST_ALL_TAC >> qpat_x_assum `yp = _` SUBST_ALL_TAC >>
  qpat_x_assum `?n. _` mp_tac >>
  Cases_on `h = al` >> ASM_REWRITE_TAC[COND_CLAUSES] >>
  PURE_REWRITE_TAC[trial_branch_occurrence_cons] >> simp[]
  >- (qpat_assum `!u v. R u v ==> _` (qspecl_then [`al`,`al`] mp_tac) >>
      qpat_assum `!u v. R u v ==> _` (qspecl_then [`al`,`bl`] mp_tac) >>
      qpat_assum `!u v. R u v ==> _` (qspecl_then [`bl`,`bl`] mp_tac) >>
      qpat_x_assum `!u v. R u v ==> _` (qspecl_then [`bl`,`HD yt`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  qpat_assum `!u v. R u v ==> _` (qspecl_then [`h`,`h`] mp_tac) >>
  qpat_x_assum `!u v. R u v ==> _` (qspecl_then [`h`,`HD yt`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem trial_expanded_mem[local]:
  !p. MEM w (FLAT (MAP (\x. if x = al then [al;bl] else [x]) p)) <=>
    MEM w p \/ (w = bl /\ MEM al p)
Proof
  Induct >> simp[] >> gen_tac >> IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem trial_expanded_path_mem[local]:
  al <> bl /\ xp = FLAT (MAP (\x. if x = al then [al;bl] else [x]) p) ++
        (if split then [l;bl] else [l]) /\ yp = p ++ [l] /\
  ~MEM bl yp /\ (split ==> l = al) ==>
  (!v. MEM v xp ==> MEM (if v = bl then al else v) yp) /\
  (!v. ~MEM (if v = bl then al else v) p ==>
       (MEM v (FRONT xp) <=> split /\ v = al))
Proof
  strip_tac >> Cases_on `split` >>
  gvs[FRONT_APPEND_NOT_NIL,trial_expanded_mem] >> metis_tac[]
QED

Theorem trial_take_window_append[local]:
  j < n /\ n <= LENGTH xs ==>
  TAKE (n-j) (DROP j (xs ++ ys)) = TAKE (n-j) (DROP j xs)
Proof
  strip_tac >> simp[DROP_APPEND1,TAKE_APPEND1] >> irule TAKE_APPEND1 >>
  simp[LENGTH_DROP]
QED

Theorem trial_window_from_head[local]:
  ALL_DISTINCT xs /\ xs = pre ++ [i] ++ post /\ EVERY P pre /\
  n < LENGTH xs /\ EL n xs = i /\ j < n ==>
  EVERY P (TAKE (n-j) (DROP j xs))
Proof
  strip_tac >>
  `LENGTH pre < LENGTH xs /\ EL (LENGTH pre) xs = i` by simp[EL_APPEND_EQN] >>
  `n = LENGTH pre` by metis_tac[EL_ALL_DISTINCT_EL_EQ] >>
  gvs[] >> simp[DROP_APPEND1,TAKE_APPEND1,LENGTH_DROP,EVERY_DROP,EVERY_TAKE]
QED

Theorem trial_block_distinct[local]:
  wf_function f /\ MEM bb f.fn_blocks ==> ALL_DISTINCT bb.bb_instructions
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[wf_function_def,fn_inst_ids_block_distinct] >>
  metis_tac[ALL_DISTINCT_MAP]
QED

Theorem trial_merge_window_left[local]:
  ALL_DISTINCT (xs ++ ys) /\ MEM i xs /\
  (j < LENGTH xs ==>
     !idx. idx < LENGTH xs /\ EL idx xs = i /\ j < idx ==>
           EVERY P (TAKE (idx-j) (DROP j xs))) /\
  idx < LENGTH (xs ++ ys) /\ EL idx (xs ++ ys) = i /\ j < idx ==>
  EVERY P (TAKE (idx-j) (DROP j (xs ++ ys)))
Proof
  strip_tac >> Cases_on `idx < LENGTH xs`
  >- (`TAKE (idx-j) (DROP j (xs ++ ys)) = TAKE (idx-j) (DROP j xs)` by
        (irule trial_take_window_append >> simp[]) >>
      `EL idx xs = i /\ j < LENGTH xs` by fs[EL_APPEND_EQN] >>
      metis_tac[]) >>
  `MEM (EL (idx-LENGTH xs) ys) ys` by (irule EL_MEM >> fs[]) >>
  fs[ALL_DISTINCT_APPEND,EL_APPEND_EQN] >> metis_tac[]
QED

Theorem trial_merge_window_right[local]:
  ALL_DISTINCT (xs ++ ys) /\ MEM i ys /\ LENGTH xs <= j /\
  (!idx. idx < LENGTH ys /\ EL idx ys = i /\ j - LENGTH xs < idx ==>
           EVERY P (TAKE (idx-(j-LENGTH xs)) (DROP (j-LENGTH xs) ys))) /\
  idx < LENGTH (xs ++ ys) /\ EL idx (xs ++ ys) = i /\ j < idx ==>
  EVERY P (TAKE (idx-j) (DROP j (xs ++ ys)))
Proof
  strip_tac >>
  `~(idx < LENGTH xs) /\ idx-LENGTH xs < LENGTH ys /\ j-LENGTH xs < idx-LENGTH xs` by fs[] >>
  `EL (idx-LENGTH xs) ys = i` by fs[EL_APPEND_EQN] >>
  simp[DROP_APPEND2] >>
  `idx-j = (idx-LENGTH xs)-(j-LENGTH xs)` by decide_tac >>
  metis_tac[]
QED

Theorem trial_add_front[local]:
  wf_function f /\ MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
  i.inst_opcode = ADD ==> MEM i (FRONT bb.bb_instructions)
Proof
  strip_tac >> `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by fs[bb_well_formed_def] >>
  `i <> LAST bb.bb_instructions` by (strip_tac >> gvs[is_terminator_def]) >>
  metis_tac[APPEND_FRONT_LAST,MEM_APPEND,MEM]
QED

Theorem trial_add_front_window[local]:
  wf_function f /\ MEM bb f.fn_blocks /\
  (!idx. idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = i /\ j < idx ==>
     EVERY P (TAKE (idx-j) (DROP j bb.bb_instructions))) /\
  idx < LENGTH (FRONT bb.bb_instructions) /\ EL idx (FRONT bb.bb_instructions) = i /\ j < idx ==>
  EVERY P (TAKE (idx-j) (DROP j (FRONT bb.bb_instructions)))
Proof
  strip_tac >> `bb.bb_instructions <> []` by metis_tac[wf_function_def,bb_well_formed_def] >>
  `bb.bb_instructions = FRONT bb.bb_instructions ++ [LAST bb.bb_instructions]` by simp[APPEND_FRONT_LAST] >>
  `idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = i` by
    (qpat_x_assum `bb.bb_instructions = _ ++ _` (fn th => ONCE_REWRITE_TAC[th]) >> simp[EL_APPEND_EQN]) >>
  `TAKE (idx-j) (DROP j bb.bb_instructions) =
     TAKE (idx-j) (DROP j (FRONT bb.bb_instructions))` by
    (qpat_x_assum `bb.bb_instructions = _ ++ _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV[th]))) >>
     irule trial_take_window_append >> simp[]) >>
  metis_tac[]
QED

Theorem m2v_add_witness_scfg_merge:
  !f g a b k ao path j jo.
    wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
    can_merge_blocks f a b /\
    lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\
    g = f with fn_blocks :=
      update_succ_phi_labels b.bb_label a.bb_label
        (replace_block a.bb_label (merge_blocks a b)
           (remove_block b.bb_label f.fn_blocks))
        (bb_succs (merge_blocks a b)) /\
    k <= 4 /\ (jo = NONE \/ jo = SOME j) /\
    is_fn_path g path /\ path <> [] /\
    (?e. fn_entry_label g = SOME e /\ HD path = e) /\
    m2v_add_witness k f ao
      (FLAT (MAP (\l. if l = a.bb_label then [a.bb_label; b.bb_label]
                      else [l]) (FRONT path)) ++
       (if LAST path = a.bb_label /\
           LENGTH (FRONT a.bb_instructions) <= j
        then [a.bb_label; b.bb_label] else [LAST path]))
      (if jo = NONE then NONE
       else if LAST path = a.bb_label /\
               LENGTH (FRONT a.bb_instructions) <= j
       then SOME (j - LENGTH (FRONT a.bb_instructions))
       else SOME j) ==>
    m2v_add_witness k g ao path jo
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `a.bb_label <> b.bb_label` by metis_tac[can_merge_blocks_distinct] >>
  `g.fn_blocks = replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks)` by
    metis_tac[trial_merge_no_phi_blocks] >>
  `wf_function g /\ fn_inst_wf g /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts g)` by
    metis_tac[trial_merge_nophi_wf] >>
  `!l. lookup_block l g.fn_blocks =
      if l = b.bb_label then NONE else if l = a.bb_label then SOME (merge_blocks a b)
      else lookup_block l f.fn_blocks` by metis_tac[trial_merge_block_lookup] >>
  `~MEM b.bb_label path` by
    (strip_tac >> `fn_reachable g b.bb_label` by metis_tac[entry_path_member_reachable] >>
     drule_all fn_reachable_has_block >> simp[]) >>
  `PERM (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g))
       (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f))` by metis_tac[trial_merge_nonterminators] >>
  `!k ao m. m2v_write_member k f ao m ==> m2v_write_member k g ao m` by metis_tac[trial_nonterm_write_member] >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  qabbrev_tac `p = FRONT path` >> qabbrev_tac `l = LAST path` >>
  `path = p ++ [l]` by simp[Abbr `p`,Abbr `l`,APPEND_FRONT_LAST] >>
  qabbrev_tac `split = (l = a.bb_label /\ LENGTH (FRONT a.bb_instructions) <= j)` >>
  qabbrev_tac `xp = FLAT (MAP (\v. if v = a.bb_label then [a.bb_label;b.bb_label] else [v]) p) ++
                           (if split then [l;b.bb_label] else [l])` >>
  qabbrev_tac `jo' = if jo = NONE then NONE else if split
       then SOME (j - LENGTH (FRONT a.bb_instructions)) else SOME j` >>
  `(split ==> l = a.bb_label) /\ (IS_SOME jo' <=> IS_SOME jo)` by
    (simp[Abbr `split`,Abbr `jo'`] >> Cases_on `jo` >> simp[] >> IF_CASES_TAC >> simp[]) >>
  `(!v. MEM v xp ==> MEM (if v = b.bb_label then a.bb_label else v) path) /\
    (!v. ~MEM (if v = b.bb_label then a.bb_label else v) p ==>
      (MEM v (FRONT xp) <=> split /\ v = a.bb_label))` by
    (irule trial_expanded_path_mem >> simp[] >> qexists `l` >> simp[Abbr `xp`]) >>
  `m2v_add_witness k f ao xp jo'` by
    (simp[Abbr `xp`,Abbr `jo'`,Abbr `split`,Abbr `p`,Abbr `l`]) >>
  `k <= (5:num)` by simp[] >>
  qpat_x_assum `m2v_add_witness k f ao xp jo'` mp_tac >>
  PURE_REWRITE_TAC[m2v_add_witness_def] >> ASM_REWRITE_TAC[] >>
  disch_then (qx_choosel_then [`wb`,`i`,`x`,`y`,`m`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `out = if wb.bb_label = a.bb_label \/ wb.bb_label = b.bb_label then merge_blocks a b else wb` >>
  `lookup_block wb.bb_label f.fn_blocks = SOME wb` by
    (irule MEM_lookup_block >> fs[wf_function_def,fn_labels_def]) >>
  `(wb.bb_label = a.bb_label ==> wb = a) /\ (wb.bb_label = b.bb_label ==> wb = b)` by metis_tac[optionTheory.SOME_11] >>
  `out.bb_label = if wb.bb_label = b.bb_label then a.bb_label else wb.bb_label` by
    (simp[Abbr `out`,merge_blocks_def] >> IF_CASES_TAC >> gvs[] >> metis_tac[]) >>
  `lookup_block out.bb_label g.fn_blocks = SOME out` by
    (Cases_on `wb.bb_label = a.bb_label` >> Cases_on `wb.bb_label = b.bb_label` >> gvs[Abbr `out`,merge_blocks_def]) >>
  `MEM out g.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `out.bb_instructions = if wb.bb_label = a.bb_label \/ wb.bb_label = b.bb_label then FRONT a.bb_instructions ++ b.bb_instructions else wb.bb_instructions` by
    (simp[Abbr `out`,merge_blocks_def] >> IF_CASES_TAC >> simp[]) >>
  `MEM i out.bb_instructions` by
    (ASM_REWRITE_TAC[] >> IF_CASES_TAC >> simp[] >> metis_tac[trial_add_front]) >>
  PURE_REWRITE_TAC[m2v_add_witness_def] >>
  qexistsl [`out`,`i`,`x`,`y`,`m`] >>
  qpat_x_assum `k <= (5:num)` (fn th => REWRITE_TAC[th]) >>
  rpt conj_tac
  >- (qpat_x_assum `MEM out g.fn_blocks` mp_tac >> simp[])
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (first_x_assum (qspecl_then [`k`,`ao`,`m`] mp_tac) >> simp[])
  >- first_assum ACCEPT_TAC >>
  qpat_x_assum `MEM wb.bb_label xp /\ _ \/ _` (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
  >- (disj1_tac >> conj_tac
      >- (qpat_x_assum `path = p ++ [l]` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
          metis_tac[]) >>
      simp[FRONT_APPEND_NOT_NIL] >> rpt gen_tac >> strip_tac >>
      `jo = SOME j` by metis_tac[optionTheory.NOT_NONE_SOME] >>
      `j' = j` by metis_tac[optionTheory.SOME_11] >>
      `ALL_DISTINCT out.bb_instructions` by metis_tac[trial_block_distinct] >>
      `out.bb_label = l` by
        (`MEM out.bb_label (p ++ [l])` by metis_tac[] >> fs[MEM_APPEND] >> metis_tac[]) >>
      Cases_on `wb.bb_label = a.bb_label`
      >- (`wb = a` by metis_tac[] >>
          `out.bb_instructions = FRONT a.bb_instructions ++ b.bb_instructions` by simp[] >>
          `MEM i (FRONT a.bb_instructions)` by metis_tac[trial_add_front] >>
          simp[] >> rpt strip_tac >> irule trial_merge_window_left >>
          `ALL_DISTINCT (FRONT a.bb_instructions ++ b.bb_instructions)` by metis_tac[] >>
          simp[] >>
          rpt strip_tac >>
          `~split` by (simp[Abbr `split`] >> decide_tac) >>
          `jo' = SOME j` by simp[Abbr `jo'`] >>
          `~MEM wb.bb_label (FRONT xp)` by metis_tac[] >>
          irule trial_add_front_window >> simp[] >> metis_tac[]) >>
      Cases_on `wb.bb_label = b.bb_label`
      >- (`wb = b /\ l = a.bb_label` by metis_tac[] >>
          `split` by (qpat_x_assum `MEM wb.bb_label xp` mp_tac >>
             simp[Abbr `xp`,trial_expanded_mem] >> Cases_on `split` >> simp[] >> metis_tac[MEM_APPEND]) >>
          `LENGTH (FRONT a.bb_instructions) <= j` by (qpat_x_assum `split` mp_tac >> simp[Abbr `split`]) >>
          `jo' = SOME (j - LENGTH (FRONT a.bb_instructions))` by simp[Abbr `jo'`] >>
          `~MEM wb.bb_label (FRONT xp)` by metis_tac[] >>
          `out.bb_instructions = FRONT a.bb_instructions ++ b.bb_instructions` by simp[] >>
          `ALL_DISTINCT (FRONT a.bb_instructions ++ b.bb_instructions)` by metis_tac[] >>
          simp[] >> rpt strip_tac >> irule trial_merge_window_right >> simp[] >> conj_tac
          >- (qpat_x_assum `!j. jo' = SOME j /\ _ ==> _` (qspec_then `j - LENGTH (FRONT a.bb_instructions)` mp_tac) >> simp[]) >>
          metis_tac[]) >>
      `~split` by metis_tac[] >>
      `jo' = SOME j` by simp[Abbr `jo'`] >>
      `~MEM wb.bb_label (FRONT xp)` by metis_tac[] >>
      simp[] >>
      qpat_x_assum `!j. jo' = SOME j /\ _ ==> _` (qspec_then `j` mp_tac) >> ASM_REWRITE_TAC[]) >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  `(!v. fn_cfg_edge f a.bb_label v ==> v = b.bb_label) /\
    (!u. fn_cfg_edge f u b.bb_label ==> u = a.bb_label)` by metis_tac[trial_merge_edge_constraints] >>
  qpat_assum `g = f with fn_blocks := _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  qpat_assum `path = p ++ [l]` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  Cases_on `wb.bb_label = b.bb_label`
  >- (`MEM a.bb_label (FRONT xp)` by
        (qpat_x_assum `?n. n < LENGTH xp - 1 /\ _` (qx_choose_then `n` strip_assume_tac) >>
         `xp <> []` by (simp[Abbr `xp`] >> IF_CASES_TAC >> simp[]) >>
         `EL n xp = a.bb_label` by metis_tac[trial_branch_forces_edges] >>
         `n < LENGTH (FRONT xp)` by simp[LENGTH_FRONT] >>
         `EL n (FRONT xp) = EL n xp` by metis_tac[EL_FRONT,NULL_EQ_NIL] >>
         metis_tac[EL_MEM]) >>
      `out.bb_label = a.bb_label /\ wb = b` by metis_tac[] >>
      `xp <> []` by (simp[Abbr `xp`] >> IF_CASES_TAC >> simp[]) >>
      `MEM a.bb_label xp` by metis_tac[MEM_FRONT_NOT_NIL] >>
      disj1_tac >> conj_tac >- metis_tac[] >>
      rpt gen_tac >> strip_tac >>
      `jo = SOME j` by metis_tac[optionTheory.NOT_NONE_SOME] >>
      `j' = j` by metis_tac[optionTheory.SOME_11] >>
      `~MEM a.bb_label p` by metis_tac[markerTheory.Abbrev_def] >>
      `split` by metis_tac[] >>
      `LENGTH (FRONT a.bb_instructions) <= j` by (qpat_x_assum `split` mp_tac >> simp[Abbr `split`]) >>
      `IS_SOME jo` by simp[] >>
      `IS_SOME jo'` by metis_tac[] >>
      `ALL_DISTINCT b.bb_instructions` by metis_tac[trial_block_distinct] >>
      `!idx. idx < LENGTH b.bb_instructions /\ EL idx b.bb_instructions = i /\
          j-LENGTH (FRONT a.bb_instructions) < idx ==>
          EVERY (\l. l.inst_opcode <> INVOKE)
            (TAKE (idx-(j-LENGTH (FRONT a.bb_instructions))) (DROP (j-LENGTH (FRONT a.bb_instructions)) b.bb_instructions))` by
        (rpt strip_tac >>
         `?pre post. b.bb_instructions = pre ++ [i] ++ post /\ EVERY (\l. l.inst_opcode <> INVOKE) pre` by metis_tac[] >>
         irule trial_window_from_head >> simp[] >>
         metis_tac[]) >>
      `out.bb_instructions = FRONT a.bb_instructions ++ b.bb_instructions` by simp[] >>
      `ALL_DISTINCT (FRONT a.bb_instructions ++ b.bb_instructions)` by metis_tac[trial_block_distinct] >>
      simp[] >> rpt strip_tac >> irule trial_merge_window_right >> simp[] >>
      metis_tac[]) >>
  disj2_tac >> conj_tac
  >- (strip_tac >>
      `IS_SOME jo'` by metis_tac[] >>
      `?pre post. wb.bb_instructions = pre ++ [i] ++ post /\ EVERY (\l. l.inst_opcode <> INVOKE) pre` by metis_tac[] >>
      qpat_x_assum `?pre post. _` strip_assume_tac >>
      Cases_on `wb.bb_label = a.bb_label`
      >- (`wb = a` by metis_tac[] >>
          `a.bb_instructions = pre ++ [i] ++ post` by metis_tac[] >>
          `post <> []` by
            (strip_tac >> `bb_well_formed a` by metis_tac[wf_function_def] >>
             `is_terminator (LAST a.bb_instructions).inst_opcode` by
               (qpat_x_assum `bb_well_formed a` mp_tac >> simp[bb_well_formed_def]) >>
             `LAST a.bb_instructions = i` by (qpat_assum `a.bb_instructions = _` (fn th => ONCE_REWRITE_TAC[th]) >> simp[LAST_APPEND_NOT_NIL]) >>
             metis_tac[is_terminator_def]) >>
          qexistsl [`pre`,`FRONT post ++ b.bb_instructions`] >>
          `FRONT a.bb_instructions = pre ++ [i] ++ FRONT post` by simp[FRONT_APPEND_NOT_NIL] >>
          simp[APPEND_ASSOC]) >>
      qexistsl [`pre`,`post`] >> simp[]) >>
  `out.bb_label = wb.bb_label` by simp[] >>
  `!u v. branch_forces (IS_SOME jo) f u v wb.bb_label ==>
     v <> a.bb_label /\
     (u = a.bb_label /\ u <> v ==> v = b.bb_label) /\
     (v = b.bb_label /\ u <> v ==> u = a.bb_label) /\
     branch_forces (IS_SOME jo) g
       (if u = b.bb_label then a.bb_label else u)
       (if v = b.bb_label then a.bb_label else v) wb.bb_label` by
    (rpt gen_tac >> strip_tac >>
     `fn_cfg_edge f v wb.bb_label /\ (u <> v ==> fn_cfg_edge f u v)` by
       metis_tac[trial_branch_forces_edges] >>
     `v <> a.bb_label` by metis_tac[] >>
     simp[] >> rpt conj_tac
     >- metis_tac[]
     >- metis_tac[] >>
     qpat_assum `g = f with fn_blocks := _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
     qpat_x_assum `g = f with fn_blocks := _` kall_tac >>
     mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`, `a` |-> `a`, `b` |-> `b`,
       `u` |-> `u`, `v` |-> `v`, `w` |-> `wb.bb_label`, `tl` |-> `IS_SOME (jo:num option)`] trial_merge_branch_transport) >>
     ASM_REWRITE_TAC[]) >>
  qpat_assum `out.bb_label = wb.bb_label` (fn th => PURE_REWRITE_TAC[th]) >>
  irule (BETA_RULE (Q.INST [`R` |-> `\u v. branch_forces (IS_SOME (jo:num option)) f u v wb.bb_label`,
                 `Rout` |-> `\u v. branch_forces (IS_SOME (jo:num option)) g u v wb.bb_label`]
          (INST_TYPE [alpha |-> stringSyntax.string_ty] trial_expanded_branch_occurrence))) >>
  qexistsl [`a.bb_label`,`b.bb_label`,`f`,`l`,`p`,`split`,`xp`] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `xp`])
QED

(* ----- P6: the inliner's split, per splice ---------------------------- *)

(* The call block B (label L) becomes B' = before ++ [JMP clone entry],
   label L, and R = after, label ret_lbl.  A forcing at u, v moves to R
   where u or v is L:
   - u = v = L: the INVOKE lies in vpre, so the INVOKE-free tail lies in
     after, and R re-witnesses with u = v (the same run);
   - u = L <> v: the INVOKE lies in upre, utl lies in after and R ends in
     JMP [Label v]; v's PHI key L becomes ret_lbl (fix_inline_phis);
   - v = L <> u cannot arise: vpre = [] and the whole of B would have to
     be INVOKE-free.
   sccp_transfer_inst does not read fn.
   PHI keys are caller labels (added after the provability read): with the
   labels free of the prefix, no key is ret_lbl before the rename.
   Supplier at P6: the caller has no PHI at all (no PHI at the lowering's
   output, kept through P1 to P5, and inlining adds none: owed). *)
Theorem trial_sccp_phi_find_repair[local]:
  !ops. ~MEM (Label fresh) ops /\ src <> fresh ==>
    FIND (\(l,op). l = (if src = old then fresh else src))
      (sccp_phi_pairs (MAP (subst_label_op old fresh) ops)) =
    OPTION_MAP (\(l,op). (if l = old then fresh else l,
                          subst_label_op old fresh op))
      (FIND (\(l,op). l = src) (sccp_phi_pairs ops))
Proof
  ho_match_mp_tac sccp_phi_pairs_ind >>
  simp[sccp_phi_pairs_def,subst_label_op_def,FIND_thm] >>
  rw[] >> gvs[sccp_phi_pairs_def,FIND_thm] >> metis_tac[]
QED

Theorem trial_sccp_phi_numeric_repair[local]:
  !xs a b.
    EVERY (\i. i.inst_opcode = PHI ==>
        ~MEM (Label fresh) i.inst_operands) xs /\
    src <> fresh /\
    a.sl_executable = b.sl_executable /\
    a.sl_targets = b.sl_targets /\
    (!x c. const_lookup vs x = CL_Const c ==> const_lookup vs' x = CL_Const c) /\
    (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) ==>
    (sccp_eval_phis_for_edge src vs xs a).sl_executable =
      (sccp_eval_phis_for_edge (if src = old then fresh else src) vs'
        (MAP (\i. if i.inst_opcode = PHI then subst_label_inst old fresh i else i) xs) b).sl_executable /\
    (sccp_eval_phis_for_edge src vs xs a).sl_targets =
      (sccp_eval_phis_for_edge (if src = old then fresh else src) vs'
        (MAP (\i. if i.inst_opcode = PHI then subst_label_inst old fresh i else i) xs) b).sl_targets /\
    !x c. const_lookup (sccp_eval_phis_for_edge src vs xs a).sl_vals x = CL_Const c ==>
      const_lookup (sccp_eval_phis_for_edge (if src = old then fresh else src) vs'
        (MAP (\i. if i.inst_opcode = PHI then subst_label_inst old fresh i else i) xs) b).sl_vals x = CL_Const c
Proof
  Induct >> simp[sccp_eval_phis_for_edge_def] >> rpt gen_tac >> strip_tac >>
  PURE_REWRITE_TAC[GSYM sccp_eval_phis_for_edge_def] >>
  first_x_assum irule >> simp[] >>
  Cases_on `h.inst_opcode = PHI` >> simp[subst_label_inst_def,sccp_eval_phi_for_edge_def] >>
  mp_tac (Q.SPEC `h.inst_operands` trial_sccp_phi_find_repair) >>
  simp[] >> strip_tac >> simp[] >>
  Cases_on `h.inst_outputs` >> simp[] >> Cases_on `t` >> simp[] >>
  Cases_on `FIND (\(l,op). l = src) (sccp_phi_pairs h.inst_operands)` >> gvs[] >>
  PairCases_on `x` >> gvs[] >>
  match_mp_tac trial_const_update_refine >> simp[] >>
  Cases_on `x1` >> gvs[const_eval_operand_def,subst_label_op_def]
QED

Theorem trial_sccp_run_phi_repair[local]:
  !xs a.
    FOLDL (\lat i. sccp_transfer_inst fn i lat) a
      (MAP (\i. if i.inst_opcode = PHI then subst_label_inst old fresh i else i) xs) =
    FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `h.inst_opcode = PHI` >>
  simp[sccp_transfer_inst_def,subst_label_inst_def]
QED

Theorem trial_inline_split_lookup[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  wf_function caller /\
  cb = EL b caller.fn_blocks /\
  r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter /\
  ~MEM r (fn_labels caller) ==>
  ?rb. lookup_block r out.fn_blocks = SOME rb /\
    rb.bb_instructions = DROP (SUC idx) cb.bb_instructions /\
    bb_succs rb = bb_succs cb /\
    idx < LENGTH cb.bb_instructions /\
    (EL idx cb.bb_instructions).inst_opcode = INVOKE /\
    (!l bb. l <> cb.bb_label /\ lookup_block l caller.fn_blocks = SOME bb ==>
      ?ob. lookup_block l out.fn_blocks = SOME ob /\
        ob.bb_instructions =
          if MEM l (bb_succs rb) then
            MAP (\i. if i.inst_opcode = PHI then subst_label_inst cb.bb_label r i else i)
               bb.bb_instructions
          else bb.bb_instructions)
Proof
  strip_tac >>
  drule functionInlinerWfTheory.find_invoke_site_indices >> simp[] >> strip_tac >>
  `MEM cb caller.fn_blocks` by metis_tac[EL_MEM] >>
  `bb_well_formed cb` by metis_tac[wf_function_def] >>
  `idx + 1 < LENGTH cb.bb_instructions` by
    metis_tac[functionInlinerWfTheory.invoke_before_terminator] >>
  `oEL b caller.fn_blocks = SOME cb` by simp[oEL_THM] >>
  qabbrev_tac `raw = SND (inline_call_site (inline_prefix ist.is_inline_count) r
      ist.is_next_inst_id caller callee b idx)` >>
  qabbrev_tac `rb = <|bb_label := r; bb_instructions := DROP (SUC idx) cb.bb_instructions|>` >>
  `lookup_block r raw.fn_blocks = SOME rb` by
    (simp[Abbr `raw`,Abbr `rb`] >> irule functionInlinerSiteLayoutTheory.inline_call_site_lookup_return >>
     fs[] >> metis_tac[]) >>
  `out = fix_inline_phis cb.bb_label r rb raw` by
    (qpat_x_assum `inline_one_site _ _ _ _ = _` mp_tac >>
     simp[inline_one_site_def,pairTheory.UNCURRY] >>
     qpat_x_assum `r = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
     qpat_x_assum `cb = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
     qpat_x_assum `Abbrev (raw = _)`
        (fn th => PURE_REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
     simp[] >> metis_tac[]) >>
  `rb.bb_instructions <> [] /\ rb.bb_label = r` by (simp[Abbr `rb`,DROP_EQ_NIL] >>
      qpat_x_assum `cb = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >> decide_tac) >>
  `cb.bb_instructions = TAKE (SUC idx) cb.bb_instructions ++ rb.bb_instructions` by
    simp[Abbr `rb`] >>
  `LAST cb.bb_instructions = LAST rb.bb_instructions` by
    (pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     simp[LAST_APPEND_NOT_NIL]) >>
  `bb_succs rb = bb_succs cb` by
    (Cases_on `rb.bb_instructions` >> Cases_on `cb.bb_instructions` >>
     gvs[bb_succs_def,bb_well_formed_def]) >>
  `~MEM rb.bb_label (bb_succs rb)` by
    (fs[fn_succs_closed_def,wf_function_def] >> metis_tac[]) >>
  qexists_tac `rb` >> rpt conj_tac
  >- (gvs[functionInlinerPhiTransportTheory.inline_fix_phis_lookup])
  >- simp[Abbr `rb`]
  >- metis_tac[] >>
  rpt gen_tac >> strip_tac >>
  `lookup_block l raw.fn_blocks = SOME bb` by
    (simp[Abbr `raw`] >> irule functionInlinerSiteLayoutTheory.inline_call_site_lookup_other >>
     metis_tac[]) >>
  `bb.bb_label = l` by metis_tac[lookup_block_member_label] >>
  gvs[functionInlinerPhiTransportTheory.inline_fix_phis_lookup] >>
  IF_CASES_TAC >> simp[] >> irule MAP_CONG >> rw[] >> gvs[]
QED

Theorem trial_invokefree_suffix_drop[local]:
  xs = pre ++ tl /\ idx < LENGTH xs /\
  (EL idx xs).inst_opcode = INVOKE /\
  EVERY (\i. i.inst_opcode <> INVOKE) tl ==>
  ?pre'. DROP (SUC idx) xs = pre' ++ tl
Proof
  strip_tac >>
  `idx < LENGTH pre` by
    (CCONTR_TAC >> gvs[arithmeticTheory.NOT_LESS,EL_APPEND2,EVERY_MEM] >>
     `idx - LENGTH pre < LENGTH tl` by decide_tac >>
     metis_tac[EL_MEM]) >>
  qexists_tac `DROP (SUC idx) pre` >> simp[DROP_APPEND1]
QED

Theorem trial_repaired_tail[local]:
  tl <> [] /\ (LAST tl).inst_opcode <> PHI /\
  EVERY (\i. i.inst_opcode <> INVOKE) tl ==>
  ?xt.
    xt = MAP (\i. if i.inst_opcode = PHI then subst_label_inst old fresh i else i) tl /\
    xt <> [] /\ LAST xt = LAST tl /\
    EVERY (\i. i.inst_opcode <> INVOKE) xt /\
    !a. FOLDL (\lat i. sccp_transfer_inst fn i lat) a xt =
        FOLDL (\lat i. sccp_transfer_inst fn i lat) a tl
Proof
  strip_tac >> simp[LAST_MAP,EVERY_MAP,subst_label_inst_def,trial_sccp_run_phi_repair] >>
  fs[EVERY_MEM] >> rw[] >> simp[subst_label_inst_def]
QED

Theorem trial_inline_tail_lookup[local]:
  lookup_block u caller.fn_blocks = SOME ub /\ ub.bb_instructions = pre ++ tl /\
  tl <> [] /\ (LAST tl).inst_opcode <> PHI /\
  EVERY (\i. i.inst_opcode <> INVOKE) tl /\
  cb = EL b caller.fn_blocks /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  wf_function caller /\
  r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter /\
  ~MEM r (fn_labels caller) ==>
  ?ob pre' tl'.
    lookup_block (if u = cb.bb_label then r else u) out.fn_blocks = SOME ob /\
    ob.bb_instructions = pre' ++ tl' /\
    tl' <> [] /\ LAST tl' = LAST tl /\
    EVERY (\i. i.inst_opcode <> INVOKE) tl' /\
    (!a. FOLDL (\lat i. sccp_transfer_inst out i lat) a tl' =
         FOLDL (\lat i. sccp_transfer_inst caller i lat) a tl)
Proof
  strip_tac >>
  drule_all trial_inline_split_lookup >> strip_tac >>
  `!a xs. FOLDL (\lat i. sccp_transfer_inst out i lat) a xs =
            FOLDL (\lat i. sccp_transfer_inst caller i lat) a xs` by
     (ONCE_REWRITE_TAC[Q.INST [`f` |-> `out`,`g` |-> `caller`] trial_transfer_fn_independent] >> simp[]) >>
  Cases_on `u = cb.bb_label`
  >- (`ub = cb` by
        (`MEM cb caller.fn_blocks` by
           (drule functionInlinerWfTheory.find_invoke_site_indices >> simp[] >> metis_tac[EL_MEM]) >>
         `lookup_block cb.bb_label caller.fn_blocks = SOME cb` by
           (irule venomExecProofsTheory.wf_lookup_block >> simp[]) >>
         qpat_x_assum `lookup_block u _ = _` mp_tac >> simp[] >>
         qpat_x_assum `cb = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >> simp[]) >>
      mp_tac (Q.INST [`xs` |-> `cb.bb_instructions`,`pre` |-> `pre`,
           `tl` |-> `tl`,`idx` |-> `idx`] trial_invokefree_suffix_drop) >>
      impl_tac >- metis_tac[] >> strip_tac >>
      qexistsl [`rb`,`pre'`,`tl`] >> gvs[])
  >>
  first_x_assum (qspecl_then [`u`,`ub`] mp_tac) >> simp[] >> strip_tac >>
  Cases_on `MEM u (bb_succs rb)`
  >- (qexistsl [`ob`,
       `MAP (\i. if i.inst_opcode = PHI then subst_label_inst cb.bb_label r i else i) pre`,
       `MAP (\i. if i.inst_opcode = PHI then subst_label_inst cb.bb_label r i else i) tl`] >>
      simp[MAP_APPEND, LAST_MAP, EVERY_MAP, subst_label_inst_def,trial_sccp_run_phi_repair] >>
      gvs[EVERY_MEM] >> rw[] >> simp[subst_label_inst_def])
  >> qexistsl [`ob`,`pre`,`tl`] >> gvs[]
QED

Theorem trial_sccp_jmp_suffix[local]:
  wf_function fn /\ lookup_block u fn.fn_blocks = SOME ub /\
  ub.bb_instructions = pre ++ tl /\ tl <> [] /\
  (LAST tl).inst_opcode = JMP /\ (LAST tl).inst_operands = [Label v] ==>
  (FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) tl).sl_executable /\
  FLOOKUP (FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) tl).sl_targets v <> NONE /\
  MEM v (bb_succs ub)
Proof
  strip_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT tl)` by
    metis_tac[trial_suffix_front_nonterm] >>
  `tl = FRONT tl ++ [LAST tl]` by simp[APPEND_FRONT_LAST] >>
  conj_tac >- simp[trial_sccp_fold_exec,sccp_bottom_def] >>
  conj_tac
  >- (pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
      simp[FOLDL_APPEND,sccp_transfer_inst_def,is_terminator_def,
        trial_sccp_fold_exec,trial_sccp_nonterm_targets,FUPDATE_LIST_THM,
        FLOOKUP_UPDATE,sccp_bottom_def]) >>
  `LAST ub.bb_instructions = LAST tl /\ ub.bb_instructions <> []` by
     simp[LAST_APPEND_NOT_NIL] >>
  simp[trial_bb_succs_mem,get_successors_def,get_label_def,is_terminator_def]
QED

Theorem trial_sccp_edge_phi_repair[local]:
  lookup_block v caller.fn_blocks = SOME vb /\
  lookup_block v out.fn_blocks = SOME ob /\
  ob.bb_instructions =
    MAP (\i. if i.inst_opcode = PHI then subst_label_inst old fresh i else i)
      vb.bb_instructions /\
  EVERY (\i. i.inst_opcode = PHI ==> ~MEM (Label fresh) i.inst_operands)
    vb.bb_instructions /\
  u <> fresh /\ FLOOKUP a.sl_targets v <> NONE /\ a.sl_executable ==>
  (sccp_edge_transfer caller u v a).sl_executable /\
  (sccp_edge_transfer out (if u = old then fresh else u) v a).sl_executable /\
  (sccp_edge_transfer caller u v a).sl_targets = FEMPTY /\
  (sccp_edge_transfer out (if u = old then fresh else u) v a).sl_targets = FEMPTY /\
  !x c. const_lookup (sccp_edge_transfer caller u v a).sl_vals x = CL_Const c ==>
    const_lookup (sccp_edge_transfer out (if u = old then fresh else u) v a).sl_vals x = CL_Const c
Proof
  strip_tac >>
  simp[sccp_edge_transfer_def] >>
  mp_tac (Q.INST [`src` |-> `u`,`vs` |-> `a.sl_vals`,
     `vs'` |-> `a.sl_vals`,`old` |-> `old`,`fresh` |-> `fresh`]
     trial_sccp_phi_numeric_repair) >>
  disch_then (qspecl_then [`vb.bb_instructions`,`a with sl_targets := FEMPTY`,
      `a with sl_targets := FEMPTY`] mp_tac) >>
  simp[m2v_ao_walk_phi_fields]
QED

Theorem branch_forces_inline_split:
  !caller callee site ist out ist' b idx u v w.
    inline_one_site caller callee site ist = SOME (out,ist') /\
    find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
    wf_function caller /\ wf_function callee /\
    EVERY (\l. !s. l <> STRCAT (inline_prefix ist.is_inline_count) s)
      (fn_labels caller) /\
    EVERY (\i. i.inst_opcode = PHI ==>
               EVERY (\op. !l. op = Label l ==> MEM l (fn_labels caller))
                 i.inst_operands)
      (fn_insts caller) /\
    branch_forces T caller u v w ==>
    branch_forces T out
      (if u = (EL b caller.fn_blocks).bb_label then
         return_block_label (inline_prefix ist.is_inline_count)
           ist.is_label_counter
       else u)
      (if v = (EL b caller.fn_blocks).bb_label then
         return_block_label (inline_prefix ist.is_inline_count)
           ist.is_label_counter
       else v)
      w
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `cb = EL b caller.fn_blocks` >>
  qabbrev_tac `r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter` >>
  `~MEM r (fn_labels caller)` by
    (CCONTR_TAC >> fs[EVERY_MEM] >>
     qpat_x_assum `!l. MEM l (fn_labels caller) ==> _` (qspec_then `r` mp_tac) >> simp[] >>
     qexists_tac `STRCAT "inline_return" (num_to_dec_string ist.is_label_counter)` >>
     simp[Abbr `r`,return_block_label_def]) >>
  `?rb. lookup_block r out.fn_blocks = SOME rb /\
    rb.bb_instructions = DROP (SUC idx) cb.bb_instructions /\
    bb_succs rb = bb_succs cb /\
    idx < LENGTH cb.bb_instructions /\
    (EL idx cb.bb_instructions).inst_opcode = INVOKE /\
    (!l bb. l <> cb.bb_label /\ lookup_block l caller.fn_blocks = SOME bb ==>
      ?ob. lookup_block l out.fn_blocks = SOME ob /\
        ob.bb_instructions =
          if MEM l (bb_succs rb) then
            MAP (\i. if i.inst_opcode = PHI then subst_label_inst cb.bb_label r i else i)
               bb.bb_instructions else bb.bb_instructions)` by
    (irule trial_inline_split_lookup >> simp[] >> qexistsl [`b`,`callee`,`ist`,`ist'`,`site`] >>
     simp[Abbr `cb`,Abbr `r`]) >>
  `!l bb. lookup_block l caller.fn_blocks = SOME bb ==> MEM l (fn_labels caller)` by
    (rpt strip_tac >> fs[fn_labels_def,MEM_MAP] >> metis_tac[lookup_block_member_label]) >>
  `!l bb pre tl. lookup_block l caller.fn_blocks = SOME bb /\ bb.bb_instructions = pre ++ tl /\
     tl <> [] /\ (LAST tl).inst_opcode <> PHI /\ EVERY (\i. i.inst_opcode <> INVOKE) tl ==>
     ?ob pre' tl'. lookup_block (if l = cb.bb_label then r else l) out.fn_blocks = SOME ob /\
       ob.bb_instructions = pre' ++ tl' /\ tl' <> [] /\ LAST tl' = LAST tl /\
       EVERY (\i. i.inst_opcode <> INVOKE) tl' /\
       !a. FOLDL (\lat i. sccp_transfer_inst out i lat) a tl' =
           FOLDL (\lat i. sccp_transfer_inst caller i lat) a tl` by
    (rpt strip_tac >> irule trial_inline_tail_lookup >> simp[] >>
     qexistsl [`b`,`callee`,`idx`,`ist`,`ist'`,`site`] >>
     simp[Abbr `cb`,Abbr `r`]) >>
  qpat_x_assum `branch_forces T caller _ _ _` mp_tac >>
  simp[branch_forces_def] >>
  Cases_on `u = v`
  >- (simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`v`,`vb`,`vpre`,`vtl`] mp_tac) >>
      simp[] >> strip_tac >>
      qexistsl [`ob`,`pre'`,`tl'`] >> simp[])
  >> simp[] >> strip_tac >>
  `MEM cb caller.fn_blocks` by
    (drule functionInlinerWfTheory.find_invoke_site_indices >> simp[Abbr `cb`] >>
     metis_tac[EL_MEM]) >>
  `lookup_block cb.bb_label caller.fn_blocks = SOME cb` by
    (irule venomExecProofsTheory.wf_lookup_block >> simp[]) >>
  `v <> cb.bb_label` by
    (strip_tac >> `vb = cb` by (qpat_x_assum `lookup_block v _ = _` mp_tac >> simp[]) >>
     `MEM (EL idx cb.bb_instructions) vb.bb_instructions` by simp[EL_MEM] >>
     fs[EVERY_MEM] >> qpat_x_assum `!i. MEM i cb.bb_instructions ==> _`
       (qspec_then `EL idx cb.bb_instructions` mp_tac) >> simp[EL_MEM]) >>
  `u <> r /\ v <> r` by (conj_tac >> strip_tac >> fs[] >> qpat_x_assum `!l bb. lookup_block l _ = _ ==> _`
       (qspec_then `r` (mp_tac)) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `!l bb pre tl. _` (qspecl_then [`u`,`ub`,`upre`,`utl`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `lookup_block (if u = cb.bb_label then r else u) out.fn_blocks = SOME ou` >>
  rename1 `ou.bb_instructions = oupre ++ outl` >>
  qpat_x_assum `!l bb. l <> cb.bb_label /\ _ ==> _` (qspecl_then [`v`,`vb`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `lookup_block v out.fn_blocks = SOME ov` >>
  qabbrev_tac `a = FOLDL (\lat i. sccp_transfer_inst caller i lat)
              (sccp_bottom with sl_executable := T) utl` >>
  `a.sl_executable /\ FLOOKUP a.sl_targets v <> NONE /\ MEM v (bb_succs ub)` by
    (simp[Abbr `a`] >> irule trial_sccp_jmp_suffix >> simp[] >> qexists_tac `u` >> simp[]) >>
  `u = cb.bb_label ==> MEM v (bb_succs rb)` by
    (strip_tac >> `ub = cb` by (qpat_x_assum `lookup_block u _ = _` mp_tac >> simp[]) >> fs[]) >>
  qabbrev_tac `a0 = sccp_edge_transfer caller u v a` >>
  qabbrev_tac `a1 = sccp_edge_transfer out (if u = cb.bb_label then r else u) v a` >>
  `a0.sl_executable /\ a1.sl_executable /\ a0.sl_targets = FEMPTY /\ a1.sl_targets = FEMPTY /\
    (!x c. const_lookup a0.sl_vals x = CL_Const c ==> const_lookup a1.sl_vals x = CL_Const c)` by
    (Cases_on `MEM v (bb_succs cb)`
     >- (simp[Abbr `a0`,Abbr `a1`] >> irule trial_sccp_edge_phi_repair >> simp[] >>
         fs[EVERY_MEM] >> rpt strip_tac >>
         `MEM i (fn_insts caller)` by metis_tac[lookup_block_member_label,MEM_fn_insts] >>
         metis_tac[])
     >> `u <> cb.bb_label` by (strip_tac >> gvs[]) >>
     simp[Abbr `a0`,Abbr `a1`,sccp_edge_transfer_def,m2v_ao_walk_phi_fields] >> fs[]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT vb.bb_instructions)` by
    (irule trial_suffix_front_nonterm >> simp[] >> qexistsl [`vb`,`caller`,`v`,`[]`] >> simp[]) >>
  `FDOM (FOLDL (\lat i. sccp_transfer_inst caller i lat) a1 vb.bb_instructions).sl_targets = {w}` by
    (mp_tac (Q.INST [`xs` |-> `FRONT vb.bb_instructions`,`i` |-> `LAST vb.bb_instructions`,
                  `a` |-> `a0`,`b` |-> `a1`,`fn` |-> `caller`,`w` |-> `w`]
              trial_sccp_jnz_run_singleton_refine) >>
     simp[APPEND_FRONT_LAST] >> metis_tac[]) >>
  `FDOM (FOLDL (\lat i. sccp_transfer_inst out i lat) a1 ov.bb_instructions).sl_targets = {w}` by
    (ONCE_REWRITE_TAC[Q.INST [`f` |-> `out`,`g` |-> `caller`] trial_transfer_fn_independent] >>
     Cases_on `MEM v (bb_succs cb)` >> fs[trial_sccp_run_phi_repair]) >>
  `ov.bb_instructions <> [] /\ (LAST ov.bb_instructions).inst_opcode = JNZ /\
    EVERY (\i. i.inst_opcode <> INVOKE) ov.bb_instructions` by
     (Cases_on `MEM v (bb_succs cb)` >> fs[] >>
      mp_tac (Q.INST [`tl` |-> `vb.bb_instructions`,`old` |-> `cb.bb_label`,
                    `fresh` |-> `r`,`fn` |-> `caller`] trial_repaired_tail) >>
      simp[] >> strip_tac >> fs[]) >>
  qexistsl [`ov`,`[]`,`ov.bb_instructions`] >> simp[] >>
  `(if u = cb.bb_label then r else u) <> v` by (rw[] >> fs[]) >>
  simp[] >> qexistsl [`oupre`,`outl`] >>
  qpat_x_assum `FDOM (FOLDL _ a1 ov.bb_instructions).sl_targets = {w}` mp_tac >>
  simp[Abbr `a`,Abbr `a1`]
QED

Theorem trial_path_index_edge:
  !i path. is_fn_path fn path /\ SUC i < LENGTH path ==>
    fn_cfg_edge fn (EL i path) (EL (SUC i) path)
Proof
  Induct >> Cases_on `path` >> simp[] >> Cases_on `t` >>
  simp[is_fn_path_def] >> metis_tac[is_fn_path_def]
QED

Theorem trial_inline_entry_path_positions[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  wf_function caller /\ wf_function callee /\
  EVERY (\l. !s. l <> STRCAT (inline_prefix ist.is_inline_count) s)
    (fn_labels caller) /\
  cut = (EL b caller.fn_blocks).bb_label /\
  r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter /\
  is_fn_path out path /\ path <> [] /\ fn_entry_label out = SOME (HD path) /\
  cpath = FILTER (\l. MEM l (fn_labels caller)) path ==>
  ~MEM r (fn_labels caller) /\ cpath <> [] /\
  LAST cpath = (if MEM (LAST path) (fn_labels caller) then LAST path else cut) /\
  (!l. MEM l (FRONT cpath) ==> MEM l (FRONT path) /\ (l = cut ==> MEM r (FRONT path))) /\
  (!n. n < LENGTH cpath - 1 ==>
     ?t. t < LENGTH path - 1 /\
         EL t path = (if EL n cpath = cut then r else EL n cpath) /\
         (0 < n /\ EL n cpath <> cut ==>
            0 < t /\ EL (t - 1) path = (if EL (n - 1) cpath = cut then r else EL (n - 1) cpath)))
Proof
  strip_tac >> drule_all m2v_inline_witness_edge_classes >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `MEM (HD path) (fn_labels caller)` by metis_tac[] >>
  mp_tac (Q.ISPECL [`\l:string. MEM l (fn_labels caller)`, `path:string list`,
                   `cut:string`, `r:string`] m2v_inline_filtered_positions) >>
  pure_rewrite_tac[LET_THM] >> BETA_TAC >> impl_tac
  >- (asm_rewrite_tac[] >> qx_gen_tac `i` >> disch_tac >>
      drule_all trial_path_index_edge >> metis_tac[]) >>
  qpat_x_assum `cpath = _` SUBST_ALL_TAC >> disch_then ACCEPT_TAC
QED

(* The witness across one splice, for an output entry path through the
   caller.  Its input path keeps the caller's labels (the clone's and
   ret_lbl drop out); the read index is the same in B', moves by idx + 1
   in R, and is the INVOKE's own index for a read in the clone.  Cases:
   - forced at L with u = v: re-witnessed at R, which the output path
     passes before the next caller label (the clone leaves only by
     JMP ret_lbl);
   - forced from L to v: (ret_lbl, v) are consecutive on the output path;
   - forced w_bb = B: the head conjunct keeps the ADD in B', label L;
   - on-path w_bb = B, read and ADD both in before, both in after, or the
     ADD before the read: B' or R holds both, on the output path; read in
     before (or the INVOKE itself) and ADD in after: the split INVOKE lies
     in the window, excluded.
   W at the output: m2v_write_member_inline_caller, whose premises are
   repeated here for that citation (the distinct ids are its premise, not
   the index's).
   Hypotheses added after the provability read, with their suppliers at P6:
   - j lies inside the path's last block in out: the read premise of the
     line read at the output (m2v_store_line_ctx and m2v_callee_ret_line ask
     j < LENGTH bb.bb_instructions with LAST path = bb.bb_label);
   - PHI keys are caller labels: the caller has no PHI at the splice, as
     for branch_forces_inline_split;
   - invoke_return_tie: a projection of the reachable INVOKE clause of
     inliner_shape_ok_at ShapeO2 of the splice's context (5-15 lines),
     supplied and carried as for m2v_write_member_inline_caller. *)
Theorem m2v_add_witness_inline_split:
  !caller callee site ist out ist' b idx a ao path j.
    inline_one_site caller callee site ist = SOME (out,ist') /\
    find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
    wf_function caller /\ fn_inst_wf caller /\
    wf_function callee /\ fn_inst_wf callee /\ param_layout_ok callee /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts caller)) /\
    (!i x. MEM i (fn_insts caller) /\
           (MEM x i.inst_outputs \/ MEM (Var x) i.inst_operands) ==>
           !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
    EVERY (\l. !s. l <> STRCAT (inline_prefix ist.is_inline_count) s)
      (fn_labels caller) /\
    EVERY (\i. i.inst_opcode = PHI ==>
               EVERY (\op. !l. op = Label l ==> MEM l (fn_labels caller))
                 i.inst_operands)
      (fn_insts caller) /\
    invoke_return_tie caller callee /\
    MEM a (fn_insts caller) /\ a.inst_opcode = ALLOCA /\
    a.inst_outputs = [ao] /\
    is_fn_path out path /\ path <> [] /\
    (?e. fn_entry_label out = SOME e /\ HD path = e) /\
    (?bb. MEM bb out.fn_blocks /\ bb.bb_label = LAST path /\
          j < LENGTH bb.bb_instructions) /\
    m2v_add_witness 0 caller ao
      (FILTER (\l. MEM l (fn_labels caller)) path)
      (SOME (if MEM (LAST path) (fn_labels caller) then j
             else if LAST path =
                     return_block_label (inline_prefix ist.is_inline_count)
                       ist.is_label_counter
             then idx + 1 + j
             else idx)) ==>
    m2v_add_witness 0 out ao path (SOME j)
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qabbrev_tac `cb = EL b caller.fn_blocks` >>
  qabbrev_tac `r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter` >>
  qabbrev_tac `cpath = FILTER (\l. MEM l (fn_labels caller)) path` >>
  qabbrev_tac `j0 = if MEM (LAST path) (fn_labels caller) then j
                    else if LAST path = r then idx + 1 + j else idx` >>
  `cb = EL b caller.fn_blocks /\
   r = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter /\
   cpath = FILTER (\l. MEM l (fn_labels caller)) path` by
    simp[Abbr `cb`, Abbr `r`, Abbr `cpath`] >>
  `MEM cb caller.fn_blocks` by
    (drule find_invoke_site_indices >> simp[Abbr `cb`, EL_MEM]) >>
  `fn_entry_label out = SOME (HD path)` by metis_tac[] >>
  `cb.bb_label = (EL b caller.fn_blocks).bb_label` by simp[Abbr `cb`] >>
  drule_all trial_inline_entry_path_positions >> strip_tac >>
  drule_all m2v_inline_witness_block_lists >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `!m. m2v_write_member 0 caller ao m ==> m2v_write_member 0 out ao m` by
    (gen_tac >> strip_tac >> drule m2v_inline_caller_write_member >>
     disch_then drule >> metis_tac[]) >>
  qpat_x_assum `m2v_add_witness 0 caller ao cpath (SOME j0)` mp_tac >>
  simp_tac (srw_ss()) [m2v_add_witness_def] >>
  disch_then (qx_choosel_then [`wbb`,`i`,`x`,`y`,`m`] (map_every assume_tac o CONJUNCTS)) >>
  `m2v_write_member 0 out ao m` by metis_tac[] >>
  qpat_x_assum `MEM wbb.bb_label cpath /\ _ \/ _`
    (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
  >- (`j0 = (if MEM (LAST path) (fn_labels caller) then j
             else if LAST path = r then SUC idx + j else idx)` by
        (qpat_assum `Abbrev (j0 = _)`
           (pure_rewrite_tac o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
         pure_rewrite_tac[arithmeticTheory.ADD1] >> REFL_TAC) >>
      `!t. ~MEM wbb.bb_label (FRONT cpath) /\ t < LENGTH wbb.bb_instructions /\
           EL t wbb.bb_instructions = i /\ j0 < t ==>
           EVERY (\x. x.inst_opcode <> INVOKE) (TAKE (t - j0) (DROP j0 wbb.bb_instructions))` by
        metis_tac[] >>
      drule_all m2v_inline_on_path_add_from_layout >>
      disch_then (qx_choose_then `wb` (map_every assume_tac o CONJUNCTS)) >>
      qexistsl [`wb`, `i`, `x`, `y`, `m`] >> asm_rewrite_tac[] >>
      disj1_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  qpat_x_assum `?pre post. wbb.bb_instructions = _ /\ _` strip_assume_tac >>
  drule_all m2v_inline_forced_add_block_from_layout >>
  disch_then (qx_choose_then `wb` (map_every assume_tac o CONJUNCTS)) >>
  `!u v. branch_forces T caller u v wbb.bb_label ==>
     branch_forces T out (if u = cb.bb_label then r else u)
                         (if v = cb.bb_label then r else v) wbb.bb_label` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `cb.bb_label = _` (pure_rewrite_tac o single) >>
     qpat_assum `r = _` (pure_rewrite_tac o single) >>
     drule_all branch_forces_inline_split >> disch_then ACCEPT_TAC) >>
  drule_all m2v_inline_force_at_projected_index >> disch_tac >>
  qexistsl [`wb`, `i`, `x`, `y`, `m`] >> asm_rewrite_tac[] >>
  disj2_tac >> asm_rewrite_tac[]
QED

Theorem m2v_ao_walk_forces_forward:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_transform_function_supply s fn = (out,s') /\
  fn_reachable fn v /\ (u <> v ==> fn_reachable fn u /\ fn_cfg_edge fn u v) /\
  branch_forces F fn u v w ==>
  branch_forces F out u v w
Proof
  cheat
QED
