(*
 * FmpLowering's stage simulation, the FMP-specific steps: a point's
 * reclaim restore, DALLOCA's 4-instruction expansion, RETPC_PARAM with the
 * root, the context entry's frame, and INVOKE's call and return.  Each
 * keeps fmpStageRel's joint relation, with the site map sm and the runner
 * lo moved as the step frees or makes sites.
 *
 * TOP-LEVEL:
 *   fmp_stage_restore        - the restores at a source point (F -> T)
 *   fmp_stage_dalloca_step   - DALLOCA against its expansion
 *   fmp_stage_retpc_step     - RETPC_PARAM, with the root before it
 *   fmp_stage_entry          - the context entry's first related point
 *   fmp_stage_invoke_call    - INVOKE, into the callee's first point
 *   fmp_stage_invoke_return  - RET, back to the caller past its INVOKE
 *)
Theory fmpStageFmpSteps
Ancestors
  fmpStageOpBase fmpStageControl fmpStageReclaimSound fmpStageRel
  fmpStageCallArity fmpStageRetStep fmpStageRetpcMarks
  fmpStageFmpStepsRetpcControl fmpStageFmpStepsRetpcFrame
  fmpStageFmpStepsRetpcPreservation fmpLowerDefs unitShapeDefs
  fmpStageFmpStepsCallMatch fmpStageFmpStepsCallAssemble
  fmpStageDallocaMarks fmpStageFmpStepsRestoreMarks
  fmpStageFmpStepsDallocaSaved fmpStageFmpStepsDallocaShared fmpStageFmpStepsDallocaFloor
  fmpStepAnalysis fmpStepStack fmpStepSupply
  fmpStageFmpStepsRestoreControl fmpStageFmpStepsRestoreCut
  fmpStageFmpStepsRestoreIdle fmpStageFmpStepsRestoreFrame
  fmpStageFmpStepsLedgerSaved fmpRestoreProps
  fmpStageFmpStepsRestoreBounds fmpStageFmpStepsRestorePosition
  fmpStageFmpStepsEntryLayout fmpStageFmpStepsEntryInitialization fmpStageFmpStepsEntryMarks
  fmpStageFmpStepsRetCaller fmpStageFmpStepsRetExec
  fmpStageFmpStepsLedgerRestrict fmpStageFmpStepsRetSource
  fmpStageFmpStepsLive fmpStageOpFrame fmpStageFmpStepsRetpcErasedLive
  fmpStageFmpStepsInvokePosition
  venomInstProofs1
  ptrStaticDiscipline o1PassContract o1ComposeSupport
  venomPassDispatcher venomPassSchedule venomLayout
  fmpStageFmpStepsCallAbi fmpStepRestrictions
  ptrDiscipline venomExecSemantics venomState venomInst finite_map words
  list rich_list fmpStageFmpStepsLedgerPartition ptrDisciplineCallCtx

Theorem fmp_stage_restore:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts ==>
  ?n t1 lo'.
    (!k. fmp_target_run k C' fn.fn_name t n t1) /\ lo' <= lo /\
    n <= 1 /\
    (n = 1 ==>
     ?fn' bb'. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
       lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
       (EL t.vs_inst_idx bb'.bb_instructions).inst_opcode = ASSIGN) /\
    fmp_stage_rel D C'
      (DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo'})
      fmp0 raw0 eom T stk PG G tn fn s lo' t1 ts
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [boolTheory.COND_CLAUSES]
    (Q.INST [`with_marks` |-> `F`] fmp_stage_restore_for))
QED

Theorem fmp_stage_entry:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  enters_block fn
    (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                vs_inst_idx := 0 |>) s1 /\
  active_inst fn inst s1 ==>
  ?n t1 lo bb' fn'.
    lookup_function name C'.ctx_functions = SOME fn' /\
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    (!k. fmp_target_run k C' name
           (vs' with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                        vs_inst_idx := 0 |>) n t1) /\
    fmp_stage_rel D C' FEMPTY (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
      [] [] FEMPTY entry_taint fn s1 lo t1 [] /\
    ((n = 0 /\ t1 = (vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) \/
     (n = 1 /\ ?id bound runner tail.
        bb'.bb_instructions = mk_inst id INITIAL_FMP [Lit bound] [runner]::tail /\
        t1 = (update_var runner (n2w (initial_fmp_value (w2n vs'.vs_initial_fmp) (w2n bound))) vs')
             with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 1|>))
Proof
  strip_tac >> drule_all fmp_stage_entry_with_marks >>
  disch_then (qx_choosel_then [`n`, `t1`, `lo`, `bb'`, `fn'`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule fmpStageRelWithMarksTheory.fmp_stage_rel_with_marks_imp >> strip_tac >>
  qexistsl_tac [`n`, `t1`, `lo`, `bb'`, `fn'`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem fmp_stage_invoke_call:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn ivk s /\ active_inst fn ivk s /\
  ~s.vs_halted /\ ivk.inst_opcode = INVOKE /\
  decode_invoke ivk = SOME (nm,ops) /\ C.ctx_entry <> SOME nm /\
  lookup_function nm C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
  enters_block callee cs s1 /\ active_inst callee inst s1 /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' ivk' t ==>
  ?ops' callee' args' cs' t1.
    ivk'.inst_opcode = INVOKE /\ decode_invoke ivk' = SOME (nm,ops') /\
    lookup_function nm C'.ctx_functions = SOME callee' /\
    eval_operands ops' t = SOME args' /\
    setup_callee callee' args' t = SOME cs' /\
    enters_block callee' cs' t1 /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F
      (<| cf_fn := fn; cf_inst := ivk; cf_state := s; cf_params := PG;
          cf_prov := G; cf_tvar := tn.t_var |> :: stk)
      (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee s1
      lo t1 ((t,lo)::ts)
Proof
  strip_tac >>
  drule_all fmp_call_match >> strip_tac >>
  mp_tac fmp_stage_invoke_call_from_match >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Theorem fmp_return_saved_restrict[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  fmp_saved_rel C' sm fmp0 raw0 stk ts /\
  EVERY (\f. w2n f.cf_state.vs_fmp <= cut) stk ==>
  fmp_saved_rel C' (DRESTRICT sm {key | FST key < cut}) fmp0 raw0 stk ts
Proof
  strip_tac >> irule fmp_saved_rel_drestrict >> simp[] >> conj_tac
  >- (rpt strip_tac >> `b < cut` suffices_by simp[FLOOKUP_DRESTRICT] >>
      `?pre rest. stk = pre ++ f::rest` by metis_tac[MEM_SPLIT] >>
      gvs[] >> drule_all fmp_stage_saved_facts >> strip_tac >>
      gvs[EVERY_MEM] >> res_tac >> decide_tac) >>
  rpt strip_tac >> `b < cut` suffices_by simp[FLOOKUP_DRESTRICT] >>
  `?pre rest. stk = pre ++ f::rest` by metis_tac[MEM_SPLIT] >>
  gvs[] >> drule_all fmp_stage_saved_facts >> strip_tac >>
  fs[EVERY_EL] >> first_x_assum (qspec_then `k` mp_tac) >>
  simp[] >> strip_tac >> fs[EVERY_MEM] >> res_tac >> decide_tac
QED

Theorem fmp_stage_invoke_return:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C (f::stk) PG G tn fn rinst s /\
  active_inst fn rinst s /\ ~s.vs_halted /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T (f::stk) PG G tn fn s lo t
    ((tc,lc)::ts) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' rinst' t /\
  step_inst k C rinst s = IntRet ret s_end /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
    SOME s' /\
  active_inst f.cf_fn inst'
    (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
  ?ret' t_end fc' ivk' t'.
    (!k'. step_inst k' C' rinst' t = IntRet ret' t_end) /\
    ret'.iret_values = ret.iret_values /\
    lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fc' /\
    active_inst fc' ivk' tc /\
    bind_outputs ivk'.inst_outputs ret'.iret_values
      (adopt_return_fmp ret' (merge_callee_state tc t_end)) = SOME t' /\
    fmp_stage_rel D C'
      (DRESTRICT sm {key | FST key < w2n f.cf_state.vs_fmp})
      fmp0 raw0 eom F stk f.cf_params
      (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var :=
         DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) lc
      (t' with vs_inst_idx := SUC tc.vs_inst_idx) ts
Proof
  strip_tac >>
  `s.vs_call_ctx = f.cf_state.vs_call_ctx` by
    (drule ptr_reachable_stack_call_ctx >> simp[]) >>
  drule_all fmp_stage_ret_exec >> strip_tac >> gvs[] >>
  `?tn0. tn0.t_var = f.cf_tvar /\
    frame_reachable vs C stk f.cf_params f.cf_prov tn0
      f.cf_fn f.cf_inst f.cf_state /\
    active_inst f.cf_fn f.cf_inst f.cf_state /\
    f.cf_inst.inst_opcode = INVOKE /\
    EVERY (\g. w2n g.cf_state.vs_fmp <= w2n f.cf_state.vs_fmp) stk` by
    (mp_tac (Q.INST [`pre` |-> `[]`, `rest` |-> `stk`,
                      `inst` |-> `rinst`] fmp_stage_saved_facts) >>
     simp[] >> metis_tac[]) >>
  `fmp_saved_rel C' (DRESTRICT sm {key | FST key < w2n f.cf_state.vs_fmp})
      (w2n vs'.vs_initial_fmp) (w2n fmp) (f::stk) ((tc,lc)::ts)` by
    (irule fmp_return_saved_restrict >> simp[] >>
     conj_tac >- fs[fmp_stage_rel_def] >> metis_tac[]) >>
  fs[fmp_saved_rel_def] >>
  drule_at (Pos (el 2)) fmp_return_caller >> simp[] >>
  disch_then drule_all >>
  disch_then (qspec_then `t` strip_assume_tac) >>
  qexistsl_tac [`j`,`t1`] >> simp[] >>
  simp[fmp_stage_rel_def] >>
  qspec_then `\u. u with vs_vars := FEMPTY` mp_tac bind_outputs_preserves >>
  simp[update_var_def] >> disch_then imp_res_tac >>
  gvs[venom_state_component_equality, adopt_return_fmp_def,
     merge_callee_state_def] >>
  fs[fmp_stage_rel_def] >>
  `!b z c id.
    FLOOKUP sm (b,z) = SOME (c,id) /\ b < w2n f.cf_state.vs_fmp ==>
    c + z <= lc /\ b + z <= w2n f.cf_state.vs_fmp` by
    (rpt strip_tac >>
     qpat_assum `fmp_frame_rel sm _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o
        SIMP_RULE (srw_ss())
          [fmp_frame_rel_def, fmp_frame_base_def, fmp_frame_lo_def, LET_THM]) >>
     qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _`
       drule >>
     simp[]) >>
  conj_tac >- metis_tac[fmp_sites_ok_return_restrict] >>
  conj_tac
  >- (qexists_tac `floor` >>
      conj_tac
      >- (irule fmp_locked_floor_ordinary_suc >> simp[] >>
          conj_tac
          >- (rpt strip_tac >>
              irule fmp_entry_phase_ordinary_suc >>
              `MEM f.cf_fn C.ctx_functions /\ o1_fn_shape C f.cf_fn` by
                (drule_all_then strip_assume_tac
                   (Q.INST [`fn` |-> `f.cf_fn`, `s` |-> `f.cf_state`,
                            `inst` |-> `f.cf_inst`] fmp_stage_frame_facts) >>
                 simp[]) >>
              `~MEM f.cf_inst.inst_opcode [PHI; RETPC_PARAM]` by simp[] >>
              metis_tac[fmp_ordinary_root_boundary]) >>
          PURE_REWRITE_TAC [fmp_locked_floor_def] >>
          qpat_assum `fmp_locked_floor _ _ _ fn s lo (f::stk) _ floor`
            (MATCH_ACCEPT_TAC o
             PURE_REWRITE_RULE [fmp_locked_floor_def, fmp_entry_snapshot_def])) >>
      conj_tac
      >- (Cases_on `floor` >> fs[] >>
          metis_tac[fmp_sites_ok_return_restrict]) >>
      metis_tac[fmp_memory_agree_drestrict]) >>
  fs[o1LowerDloadSharedTheory.ld_shared_agree_def]
QED
