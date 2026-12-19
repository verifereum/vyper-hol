Theory algebraicOptRangeProofs
Ancestors
  rangeAnalysisDefs rangeAnalysisProofs rangePassProofs rangeIterationProofs algebraicOptDefs venomExecSemantics unitShapeDefs o2UnitShapeDefs
  passSimulationDefs dfgAnalysisProps dfAnalyzeWidenDefs dfAnalyzeDefs finite_map
  venomFnInstsProofs list

Definition ao_range_edge_probe_def:
  ao_range_edge_probe = mk_raw_function "edge_probe"
    [<| bb_label := "entry"; bb_instructions :=
       [mk_inst 0 GT [Var "input"; Lit 5w] ["cond"];
        mk_inst 1 JNZ [Var "cond"; Label "dst"; Label "dst"] []] |>;
     <| bb_label := "dst"; bb_instructions :=
       [mk_inst 2 GT [Var "input"; Lit 5w] ["result"];
        mk_inst 3 STOP [] []] |>]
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

Definition ao_range_backedge_probe_def:
  ao_range_backedge_probe = mk_raw_function "backedge_probe"
    [<| bb_label := "entry"; bb_instructions :=
       [mk_inst 0 ASSIGN [Lit 7w] ["x"];mk_inst 1 JMP [Label "tail"] []] |>;
     <| bb_label := "tail"; bb_instructions :=
       [mk_inst 2 JMP [Label "entry"] []] |>]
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

Definition ao_range_backedge_result_def:
  ao_range_backedge_result = ao_range_backedge_final with dws_inst :=
    FUNION (FEMPTY |+ (("tail",0),SOME FEMPTY) |+ (("tail",1),SOME FEMPTY))
      (FUNION (FEMPTY |+ (("entry",0),SOME FEMPTY)
        |+ (("entry",1),SOME (FEMPTY |+ ("x",VR_Range 7 7)))
        |+ (("entry",2),SOME (FEMPTY |+ ("x",VR_Range 7 7)))) FEMPTY)
End

Definition ao_range_external_probe_def:
  ao_range_external_probe = mk_raw_function "external_probe"
    [<| bb_label := "entry"; bb_instructions :=
       [mk_inst 0 JMP [Label "tail"] []] |>;
     <| bb_label := "tail"; bb_instructions :=
       [mk_inst 1 JNZ [Var "external";Label "done";Label "entry"] []] |>;
     <| bb_label := "done"; bb_instructions := [mk_inst 2 STOP [] []] |>]
End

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

Triviality ao_range_fold_write_support:
  ∀outs rs r outputs.
    FDOM rs SUBSET outputs ∧ set outs SUBSET outputs ⇒
    FDOM (FOLDL (λacc out. rs_write acc out r) rs outs) SUBSET outputs
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[ao_range_write_support]
QED

Theorem ao_range_evaluate_support:
  MEM inst (fn_insts fn) /\ FDOM rs SUBSET ao_range_outputs fn ==>
  FDOM (range_evaluate_inst dfg inst rs) SUBSET ao_range_outputs fn
Proof
  strip_tac >> simp[range_evaluate_inst_def] >>
  IF_CASES_TAC >> simp[] >> irule ao_range_fold_write_support >>
  simp[ao_range_outputs_def, pred_setTheory.SUBSET_DEF] >> metis_tac[]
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

Triviality ao_range_edge_support:
  wf_ssa fn ∧ ao_range_cache_support (ao_range_outputs fn) st ⇒
  FDOM (range_edge_state (dfg_build_function fn) fn.fn_blocks st p lbl)
    SUBSET ao_range_outputs fn
Proof
  strip_tac >> simp[range_edge_state_def, df_widen_boundary_def] >>
  Cases_on `FLOOKUP st.dws_boundary p` >> simp[] >>
  rename1 `FLOOKUP st.dws_boundary p = SOME opt` >>
  Cases_on `opt` >> simp[] >>
  irule ao_range_branch_support >>
  fs[ao_range_cache_support_def] >> res_tac >> fs[ao_range_opt_support_def]
QED

Triviality ao_range_join_fold_support:
  ∀xs rs outputs.
    FDOM rs SUBSET outputs ∧ EVERY (λs. FDOM s SUBSET outputs) xs ⇒
    FDOM (FOLDL range_join_two rs xs) SUBSET outputs
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  simp[range_join_two_def, finite_mapTheory.FDOM_FMAP] >>
  ASM_SET_TAC[]
QED

Triviality ao_range_join_states_support:
  ∀xs outputs.
    EVERY (λs. FDOM s SUBSET outputs) xs ⇒
    FDOM (range_join_states xs) SUBSET outputs
Proof
  Cases >> simp[range_join_states_def, ao_range_normalize_support,
                ao_range_join_fold_support]
QED

Triviality ao_range_block_entry_support:
  wf_ssa fn ∧ ao_range_cache_support (ao_range_outputs fn) st ⇒
  FDOM (range_block_entry (cfg_analyze fn) (dfg_build_function fn)
    fn.fn_blocks st lbl n) SUBSET ao_range_outputs fn
Proof
  strip_tac >> simp[range_block_entry_def] >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >> simp[] >>
  `FDOM (range_join_states (MAP (λp. range_edge_state (dfg_build_function fn)
    fn.fn_blocks st p lbl) (h::t))) SUBSET ao_range_outputs fn` by
    (irule ao_range_join_states_support >>
     simp[EVERY_MAP, EVERY_MEM] >> metis_tac[ao_range_edge_support]) >>
  Cases_on `df_widen_entry NONE st lbl` >> fs[] >>
  IF_CASES_TAC >> simp[range_widen_states_def, finite_mapTheory.FDOM_FMAP]
QED

Triviality ao_range_phi_support:
  ∀insts rs.
    EVERY (λi. MEM i (fn_insts fn)) insts ∧ FDOM rs SUBSET ao_range_outputs fn ⇒
    FDOM (range_phi_writes dfg bbs st lbl insts rs) SUBSET ao_range_outputs fn
Proof
  Induct >> simp[range_phi_writes_def] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[] >>
  first_x_assum irule >> simp[] >>
  Cases_on `h.inst_outputs` >> simp[] >>
  rename1 `h.inst_outputs = out::rest` >> Cases_on `rest` >> simp[] >>
  irule ao_range_write_support >> simp[ao_range_outputs_def] >> qexists_tac `h` >> simp[]
QED

Triviality ao_range_fold_cache_support:
  ∀insts (lbl:string) idx acc im.
    EVERY (λi. MEM i (fn_insts fn)) insts ∧
    ao_range_opt_support (ao_range_outputs fn) acc ∧
    (∀k v. FLOOKUP im k = SOME v ⇒ ao_range_opt_support (ao_range_outputs fn) v) ⇒
    ao_range_opt_support (ao_range_outputs fn)
      (FST (df_fold_forward (range_transfer_opt (dfg,bbs)) lbl insts idx acc im)) ∧
    (∀k v. FLOOKUP (SND (df_fold_forward (range_transfer_opt (dfg,bbs))
      lbl insts idx acc im)) k = SOME v ⇒ ao_range_opt_support (ao_range_outputs fn) v)
Proof
  Induct >- (simp[df_fold_forward_def, finite_mapTheory.FLOOKUP_UPDATE] >>
             rw[AllCaseEqs()] >> metis_tac[]) >>
  simp[df_fold_forward_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`lbl`, `idx + 1`,
    `range_transfer_opt (dfg,bbs) h acc`, `im |+ ((lbl,idx),acc)`] mp_tac) >>
  simp[] >> impl_tac
  >- (conj_tac >- metis_tac[ao_range_transfer_support] >>
      rw[finite_mapTheory.FLOOKUP_UPDATE] >> metis_tac[]) >> simp[]
QED

Triviality ao_range_slots_support:
  ∀(xs:num list) (im:(string # num, range_state option) fmap) value lbl outputs.
    ao_range_opt_support outputs value ∧
    (∀k v. FLOOKUP im k = SOME v ⇒ ao_range_opt_support outputs v) ⇒
    ∀k v. FLOOKUP (FOLDL (λm i. m |+ ((lbl,i),value)) im xs) k = SOME v ⇒
      ao_range_opt_support outputs v
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`im |+ ((lbl,h),value)`, `value`, `lbl`, `outputs`] mp_tac) >>
  impl_tac >- (simp[finite_mapTheory.FLOOKUP_UPDATE] >>
               rw[AllCaseEqs()] >> metis_tac[]) >>
  simp[]
QED

Triviality ao_range_visit_support:
  wf_ssa fn ∧ ao_range_cache_support (ao_range_outputs fn) st ⇒
  ao_range_cache_support (ao_range_outputs fn)
    (range_visit (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks lbl st)
Proof
  strip_tac >> simp[range_visit_def] >>
  qabbrev_tac `insts = case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions` >>
  qabbrev_tac `j = range_block_entry (cfg_analyze fn) (dfg_build_function fn)
    fn.fn_blocks st lbl (df_widen_visits st lbl + 1)` >>
  `FDOM j SUBSET ao_range_outputs fn` by
    (simp[Abbr `j`, ao_range_block_entry_support]) >>
  `EVERY (λi. MEM i (fn_insts fn)) insts` by
    (Cases_on `lookup_block lbl fn.fn_blocks` >> gvs[Abbr `insts`, EVERY_MEM] >>
     metis_tac[venomExecPropsTheory.lookup_block_MEM, venomFnInstsProofsTheory.MEM_fn_insts]) >>
  qabbrev_tac `e = range_phi_writes (dfg_build_function fn) fn.fn_blocks st lbl insts j` >>
  `FDOM e SUBSET ao_range_outputs fn` by simp[Abbr `e`, ao_range_phi_support] >>
  pairarg_tac >> simp[] >>
  fs[ao_range_cache_support_def] >>
  mp_tac (Q.SPECL [`insts`, `lbl`, `0`, `SOME e`, `st.dws_inst`]
    (Q.INST [`dfg` |-> `dfg_build_function fn`, `bbs` |-> `fn.fn_blocks`]
      ao_range_fold_cache_support)) >>
  simp[ao_range_opt_support_def, ao_range_cache_support_def] >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  simp[ao_range_cache_support_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt conj_tac
  >- (rw[AllCaseEqs()] >> metis_tac[])
  >- (rw[AllCaseEqs(), ao_range_opt_support_def] >> metis_tac[ao_range_opt_support_def]) >>
  mp_tac (Q.SPECL [`COUNT_LIST (phi_prefix_length insts)`, `im`, `SOME j`,
    `lbl`, `ao_range_outputs fn`] ao_range_slots_support) >>
  simp[ao_range_opt_support_def] >>
  impl_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Triviality ao_range_unknown_support:
  ao_range_cache_support (outputs:string set) (range_unknown fn : range_state option df_widen_state)
Proof
  simp[range_unknown_def] >>
  qsuff_tac `∀bbs (st:range_state option df_widen_state). ao_range_cache_support outputs st ⇒
    ao_range_cache_support outputs
      (FOLDL (λst bb. st with <|
        dws_inst := FOLDL (λm i. m |+ ((bb.bb_label,i),SOME FEMPTY)) st.dws_inst
                     (COUNT_LIST (LENGTH bb.bb_instructions + 1));
        dws_boundary := st.dws_boundary |+ (bb.bb_label,SOME FEMPTY);
        dws_entry := st.dws_entry |+ (bb.bb_label,SOME FEMPTY) |>) st bbs)`
  >- (strip_tac >> first_x_assum irule >>
      simp[ao_range_cache_support_def, finite_mapTheory.FLOOKUP_EMPTY]) >>
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >>
  fs[ao_range_cache_support_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt conj_tac
  >- (rw[AllCaseEqs()] >> simp[ao_range_opt_support_def] >> metis_tac[])
  >- (rw[AllCaseEqs()] >> simp[ao_range_opt_support_def] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`COUNT_LIST (LENGTH h.bb_instructions + 1)`, `st.dws_inst`,
    `SOME FEMPTY`, `h.bb_label`, `outputs`] ao_range_slots_support) >>
  simp[ao_range_opt_support_def] >>
  impl_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Theorem ao_range_analyze_support:
  wf_ssa fn ==> ao_range_cache_support (ao_range_outputs fn) (range_analyze fn)
Proof
  strip_tac >> simp[range_analyze_def] >>
  Cases_on `fn_entry_label fn`
  >- simp[ao_range_cache_support_def, finite_mapTheory.FLOOKUP_EMPTY] >>
  simp[] >> rename1 `fn_entry_label fn = SOME entry` >>
  Cases_on `OWHILE (λ(wl,st). wl ≠ [])
    (range_step (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks)
    ([entry], <| dws_inst := FEMPTY; dws_boundary := FEMPTY; dws_entry := FEMPTY; dws_visits := FEMPTY |>)`
  >- simp[ao_range_unknown_support] >>
  rename1 `OWHILE _ _ _ = SOME result` >>
  PairCases_on `result` >> simp[] >>
  mp_tac (WhileTheory.OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:string list # range_state option df_widen_state``]
    |> Q.INST [`P` |-> `λ(wl,st). ao_range_cache_support (ao_range_outputs fn) st`]) >>
  disch_then (qspecl_then [`λ(wl,st). wl ≠ []`,
    `range_step (cfg_analyze fn) (dfg_build_function fn) fn.fn_blocks`,
    `([entry], <| dws_inst := FEMPTY; dws_boundary := FEMPTY; dws_entry := FEMPTY; dws_visits := FEMPTY |>)`] mp_tac) >>
  simp[] >> impl_tac
  >- (conj_tac
      >- simp[ao_range_cache_support_def, finite_mapTheory.FLOOKUP_EMPTY] >>
      Cases >> Cases_on `q` >> simp[range_step_def] >>
      rpt strip_tac >> IF_CASES_TAC >> simp[ao_range_visit_support]) >>
  simp[]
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
  strip_tac >>
  `bb.bb_label = lbl` by metis_tac[venomExecPropsTheory.lookup_block_label] >>
  `range_sound (df_widen_at NONE (range_analyze fn) lbl idx) s` by
    (Cases_on `df_widen_at NONE (range_analyze fn) lbl idx` >>
     gvs[range_at_inst_def, range_sound_def, range_unwrap_def]) >>
  mp_tac (Q.SPECL [`fn`, `bb`, `idx`, `fuel`, `ctx`, `s`, `s'`] range_step_query_sound) >>
  simp[] >> Cases_on `df_widen_at NONE (range_analyze fn) lbl (SUC idx)` >>
  simp[range_at_inst_def, range_sound_def, range_unwrap_def,
       rangeEvalDefsTheory.in_range_state_def]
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

Theorem ao_range_source_jnz_distinct:
  !fn inst c t f.
    EVERY o2_label_positions_ok (fn_insts fn) /\
    MEM inst (fn_insts fn) /\
    inst.inst_opcode = JNZ /\
    inst.inst_operands = [c;Label t;Label f] ==> t <> f
Proof
  rpt strip_tac >>
  `o2_label_positions_ok inst` by gvs[listTheory.EVERY_MEM] >>
  qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
  simp[Once o2_label_positions_ok_def] >>
  simp[unitShapeDefsTheory.label_positions_ok_def]
QED
