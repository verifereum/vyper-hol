Theory functionInlinerSiteGuard
Ancestors
  fmpRestoreEraseProps
  taintAgree[qualified,ignore_grammar] contextActiveInstProps
  o1PassContract venomExecProofs venomInstProofs1 allocaFrontierBound
  functionInlinerSiteInv functionInlinerContract ptrDiscipline unitTransformDefs
  decodeStopReach decodeAbortDefs lowerDloadDefs lowerDloadRequestObservation opcodeClass
  o1LowerDloadOccurrence contextRawReachable unitMemInv
  concretizePtrCoverageStaticMemReachability
  venomExecSemantics contextCodegenRel venomInst venomState venomWf
  finite_map pred_set words list

Definition inliner_allocation_fits_def:
  inliner_allocation_fits vs C inst s <=>
    ((inst.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas inst.inst_id = NONE) ==>
     s.vs_alloca_next + alloca_size inst < dimword (:256) /\
     (ctx_has_dalloca C ==>
      s.vs_alloca_next + alloca_size inst <= w2n vs.vs_initial_fmp)) /\
    dalloca_no_wrap inst s
End

Theorem inliner_headroom_step:
  inliner_headroom_at C s /\ step_inst fuel C i s = OK t /\
  ~MEM i.inst_opcode [INVOKE; ALLOCA; DALLOCA; SETFMP; DRET] ==>
  inliner_headroom_at C t
Proof
  simp[] >> strip_tac >>
  `step_inst_base i s = OK t` by metis_tac[step_inst_non_invoke] >>
  `t.vs_fmp = s.vs_fmp` by metis_tac[taintAgreeTheory.step_inst_base_OK_fmp_frame] >>
  `t.vs_alloca_next = s.vs_alloca_next` by
    metis_tac[venomMemPropsTheory.step_inst_base_preserves_alloca_next] >>
  fs[inliner_headroom_at_def]
QED

Definition inliner_checked_reachable_at_def:
  inliner_checked_reachable_at retaint vs C stk PG G tn fn i s <=>
    vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
    frame_reachable_while retaint
      (\G tn fn inst s. inliner_allocation_fits vs C inst s /\
         inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s)
      vs C stk PG G tn fn i s
End

Definition inliner_checked_reachable_f_def:
  inliner_checked_reachable = inliner_checked_reachable_at F
End

Theorem inliner_checked_reachable_def =
  PURE_REWRITE_RULE [GSYM inliner_checked_reachable_f_def]
    (Q.INST [`retaint` |-> `F`] (SPEC_ALL inliner_checked_reachable_at_def))

Inductive guarded_frame_reachable_at:
[~entry:]
  (!vs0 ctx name fn lbl inst s1.
     ctx.ctx_entry = SOME name /\
     lookup_function name ctx.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     enters_block fn
       (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s1 /\
     active_inst fn inst s1 /\
     vs0.vs_alloca_next < dimword (:256) /\
     (ctx_has_dalloca ctx ==> vs0.vs_alloca_next <= w2n vs0.vs_initial_fmp) ==>
     guarded_frame_reachable_at retaint vs0 ctx [] [] FEMPTY entry_taint fn inst s1)
[~next:]
  (!vs0 ctx stk PG G tn fn inst inst' s s' fuel.
     guarded_frame_reachable_at retaint vs0 ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
     inliner_allocation_fits vs0 ctx inst s /\
     ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = OK s' /\
     active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
     guarded_frame_reachable_at retaint vs0 ctx stk PG (step_prov PG G inst s')
       (mode_step_taint retaint inst s s' tn) fn inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx))
[~block:]
  (!vs0 ctx stk PG G tn fn inst inst' s s' s1 fuel.
     guarded_frame_reachable_at retaint vs0 ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
     inliner_allocation_fits vs0 ctx inst s /\
     is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
     guarded_frame_reachable_at retaint vs0 ctx stk PG (entry_prov fn s' G)
       (entry_taint_vars fn s' tn) fn inst' s1)
[~call:]
  (!vs0 ctx stk PG G tn caller inv s nm ops callee args cs s1 inst.
     guarded_frame_reachable_at retaint vs0 ctx stk PG G tn caller inv s /\
     active_inst caller inv s /\
     inliner_allocation_fits vs0 ctx inv s /\
     inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm ctx.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee inst s1 ==>
     guarded_frame_reachable_at retaint vs0 ctx
       (<| cf_fn := caller; cf_inst := inv; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY (callee_entry_taint retaint G tn callee inv) callee inst s1)
[~ret:]
  (!vs0 ctx f stk PG G tn fn rinst s ret s_end s' inst' fuel.
     guarded_frame_reachable_at retaint vs0 ctx (f::stk) PG G tn fn rinst s /\
     active_inst fn rinst s /\
     inliner_allocation_fits vs0 ctx rinst s /\
     step_inst fuel ctx rinst s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
       SOME s' /\
     active_inst f.cf_fn inst'
       (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     guarded_frame_reachable_at retaint vs0 ctx stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx))
End

Definition guarded_frame_reachable_f_def:
  guarded_frame_reachable = guarded_frame_reachable_at F
End

Theorem guarded_frame_reachable_entry =
  PURE_REWRITE_RULE [GSYM guarded_frame_reachable_f_def, mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` guarded_frame_reachable_at_entry)

Theorem guarded_frame_reachable_next =
  PURE_REWRITE_RULE [GSYM guarded_frame_reachable_f_def, mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` guarded_frame_reachable_at_next)

Theorem guarded_frame_reachable_block =
  PURE_REWRITE_RULE [GSYM guarded_frame_reachable_f_def, mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` guarded_frame_reachable_at_block)

Theorem guarded_frame_reachable_call =
  PURE_REWRITE_RULE [GSYM guarded_frame_reachable_f_def, mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` guarded_frame_reachable_at_call)

Theorem guarded_frame_reachable_ret =
  PURE_REWRITE_RULE [GSYM guarded_frame_reachable_f_def, mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` guarded_frame_reachable_at_ret)

Theorem guarded_frame_reachable_rules =
  PURE_REWRITE_RULE [GSYM guarded_frame_reachable_f_def, mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` guarded_frame_reachable_at_rules)

Theorem guarded_frame_reachable_ind =
  PURE_REWRITE_RULE [GSYM guarded_frame_reachable_f_def, mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` guarded_frame_reachable_at_ind)

Theorem guarded_frame_reachable_strongind =
  PURE_REWRITE_RULE [GSYM guarded_frame_reachable_f_def, mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` guarded_frame_reachable_at_strongind)

Theorem guarded_frame_reachable_cases =
  PURE_REWRITE_RULE [GSYM guarded_frame_reachable_f_def, mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` guarded_frame_reachable_at_cases)

Theorem guarded_frame_reachable_plain:
  !vs C stk PG G tn fn inst s.
    guarded_frame_reachable vs C stk PG G tn fn inst s ==>
    frame_reachable F vs C stk PG G tn fn inst s
Proof
  ho_match_mp_tac guarded_frame_reachable_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[frame_reachable_entry]
  >- metis_tac[SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_next)]
  >- metis_tac[frame_reachable_block]
  >- metis_tac[SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_call)]
  >> metis_tac[frame_reachable_ret]
QED

Theorem guarded_frame_reachable_members:
  !vs C stk PG G tn fn inst s.
    guarded_frame_reachable vs C stk PG G tn fn inst s ==>
    active_inst fn inst s /\ MEM fn C.ctx_functions /\
    EVERY (\f. MEM f.cf_fn C.ctx_functions) stk
Proof
  ho_match_mp_tac guarded_frame_reachable_ind >>
  simp[] >> rpt strip_tac >> metis_tac[lookup_function_MEM]
QED

Theorem frame_reachable_guarded:
  !vs C stk PG G tn fn inst s.
    EVERY wf_function C.ctx_functions /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
    frame_reachable F vs C stk PG G tn fn inst s ==>
    guarded_frame_reachable vs C stk PG G tn fn inst s
Proof
  `!vs C stk PG G tn fn inst s.
     frame_reachable F vs C stk PG G tn fn inst s ==>
     EVERY wf_function C.ctx_functions /\
     inlined_frames_fit vs C /\ inlined_dallocas_fit vs C ==>
     guarded_frame_reachable vs C stk PG G tn fn inst s`
  suffices_by metis_tac[] >>
  ho_match_mp_tac (SRULE [mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` frame_reachable_strongind)) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac
  >- (rename1 `active_inst fn inst s` >>
      `raw_reachable vs C fn inst s` by metis_tac[raw_reachable_entry] >>
      fs[inlined_frames_fit_def] >> metis_tac[guarded_frame_reachable_entry]) >>
  `!fn inst s. raw_reachable vs C fn inst s ==>
       inliner_allocation_fits vs C inst s` by
    (fs[inlined_frames_fit_def, inlined_dallocas_fit_def,
        inliner_allocation_fits_def] >> metis_tac[]) >>
  drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
  first_x_assum (drule_then assume_tac) (* allocation fit at the predecessor *)
  >- metis_tac[guarded_frame_reachable_next]
  >- metis_tac[guarded_frame_reachable_block]
  >- metis_tac[guarded_frame_reachable_call]
  >> metis_tac[guarded_frame_reachable_ret]
QED

Theorem inl_reach_strengthen:
  !Q vs C stk PG G tn fn inst s.
    frame_reachable_while F Q vs C stk PG G tn fn inst s ==>
    (!stk PG G tn fn inst s.
       frame_reachable F vs C stk PG G tn fn inst s /\ Q G tn fn inst s ==>
       R G tn fn inst s) ==>
    frame_reachable_while F R vs C stk PG G tn fn inst s
Proof
  ho_match_mp_tac frame_reachable_while_strongind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >- (irule frame_reachable_while_entry >> metis_tac[])
  >- (irule frame_reachable_while_next >> simp[] >>
      metis_tac[frame_reachable_while_unrestricted])
  >- (irule frame_reachable_while_block >> simp[] >>
      metis_tac[frame_reachable_while_unrestricted])
  >- (irule frame_reachable_while_call >> simp[] >>
      metis_tac[frame_reachable_while_unrestricted])
  >> irule frame_reachable_while_ret >> simp[] >>
  metis_tac[frame_reachable_while_unrestricted]
QED

Theorem inliner_checked_reachable_decode:
  inliner_checked_reachable vs C stk PG G tn fn i s ==>
  frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s
Proof
  simp[inliner_checked_reachable_def] >> strip_tac >>
  drule inl_reach_strengthen >> disch_then irule >> simp[]
QED

Theorem inl_frame_reachable_while_guarded:
  !Q vs C stk PG G tn fn i s. frame_reachable_while F Q vs C stk PG G tn fn i s ==>
    vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
    (!G tn fn i s. Q G tn fn i s ==> inliner_allocation_fits vs C i s) ==>
    guarded_frame_reachable vs C stk PG G tn fn i s
Proof
  ho_match_mp_tac (SRULE [mode_step_taint_false, callee_entry_taint_false]
    (Q.SPEC `F` frame_reachable_while_ind)) >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >- metis_tac[guarded_frame_reachable_entry]
  >- metis_tac[guarded_frame_reachable_next]
  >- metis_tac[guarded_frame_reachable_block]
  >- metis_tac[guarded_frame_reachable_call] >>
  metis_tac[guarded_frame_reachable_ret]
QED

Theorem inliner_checked_reachable_guarded:
  inliner_checked_reachable vs C stk PG G tn fn i s ==>
  guarded_frame_reachable vs C stk PG G tn fn i s
Proof
  simp[inliner_checked_reachable_def] >> strip_tac >>
  drule_then irule inl_frame_reachable_while_guarded >> simp[]
QED

Theorem inliner_checked_reachable_from_fits:
  EVERY wf_function C.ctx_functions /\ inlined_frames_fit vs C /\
  inlined_dallocas_fit vs C /\ inliner_headroom_ok vs C /\
  frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s ==>
  inliner_checked_reachable vs C stk PG G tn fn i s /\ inliner_headroom_at C s
Proof
  strip_tac >>
  `!a b c d f j t. frame_reachable F vs C a b c d f j t ==>
      raw_reachable vs C f j t` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  `raw_reachable vs C fn i s` by
    metis_tac[frame_reachable_while_unrestricted] >>
  `!f j t. raw_reachable vs C f j t ==>
      inliner_allocation_fits vs C j t /\ inliner_headroom_at C t` by
    (fs[inlined_frames_fit_def, inlined_dallocas_fit_def, inliner_allocation_fits_def,
        inliner_headroom_ok_def, mem_inv_raw_reachable] >> metis_tac[]) >>
  simp[inliner_checked_reachable_def] >>
  `vs.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (fs[inlined_frames_fit_def] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (drule inl_reach_strengthen >> disch_then irule >> metis_tac[]) >>
  metis_tac[]
QED

Definition inliner_guarded_access_at_def:
  inliner_guarded_access_at retaint lo C vs <=>
    lo <= vs.vs_alloca_next /\
    !stk PG G tn fn inst s.
      guarded_frame_reachable_at retaint vs C stk PG G tn fn inst s ==>
      allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s) /\
      (inliner_checked_reachable_at retaint vs C stk PG G tn fn inst s /\
       inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s ==>
        access_ok lo G fn inst s /\ taint_ok fn tn inst s /\
        (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) inst s))
End

Definition inliner_guarded_access_f_def:
  inliner_guarded_access = inliner_guarded_access_at F
End

Theorem inliner_guarded_access_def =
  PURE_REWRITE_RULE [GSYM inliner_guarded_access_f_def, GSYM guarded_frame_reachable_f_def, GSYM inliner_checked_reachable_f_def]
    (Q.INST [`retaint` |-> `F`] (SPEC_ALL inliner_guarded_access_at_def))

Theorem inl_entry_occurrence_annotation:
  s.vs_allocas = FEMPTY ==>
  occurrence_annotation_ok fl 1 0 [] FEMPTY [] FEMPTY [] [] FEMPTY s
Proof
  simp[occurrence_annotation_ok_def, occurrence_allocas_ok_def,
       occurrence_env_ok_def, occurrence_saved_ok_def]
QED

Theorem inliner_guarded_access_from_discipline:
  ptr_discipline F lo C vs /\
  (!stk PG G tn fn inst s.
     frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
       vs C stk PG G tn fn inst s /\ ~cut_safe_decode_stop G tn fn s ==>
     ptr_state_ok lo G tn fn inst s) /\
  inliner_uncut_rfp_checked lo C vs ==>
  inliner_guarded_access lo C vs
Proof
  strip_tac >> fs[ptr_discipline_def, inliner_uncut_rfp_checked_def] >>
  simp[inliner_guarded_access_def] >> rpt gen_tac >> strip_tac >>
  conj_tac
  >- (drule_then assume_tac guarded_frame_reachable_plain >>
      drule_then strip_assume_tac frame_reachable_decode_stop_fields
      >- metis_tac[] >>
      fs[allocas_from_def, allocas_below_fmp_def] >> metis_tac[]) >>
  conj_tac
  >- (strip_tac >>
      drule_then assume_tac guarded_frame_reachable_plain >>
      drule_then strip_assume_tac frame_reachable_decode_stop_fields
      >- metis_tac[] >>
      fs[allocas_below_fmp_def] >> metis_tac[]) >>
  strip_tac >> drule_then assume_tac inliner_checked_reachable_decode >>
  fs[ptr_state_ok_def] >> metis_tac[]
QED

Theorem inliner_guarded_frame_access:
  inliner_guarded_access lo C vs /\
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s ==>
  access_ok lo G fn i s /\ taint_ok fn tn i s
Proof
  simp[inliner_guarded_access_def] >> metis_tac[]
QED

Theorem inl_guarded_ordinary_access:
  inliner_guarded_access lo C vs /\
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  access_ok lo G (fn with fn_blocks := []) i s /\ taint_ok fn tn i s
Proof
  strip_tac >> fs[inliner_guarded_access_def] >>
  first_x_assum drule >> strip_tac >>
  fs[access_ok_def, in_revert_forward_def, revert_forward_at_def, lookup_block_def, FIND_def, INDEX_FIND_def] >>
  qpat_x_assum `inliner_checked_reachable vs C stk PG G tn fn i s /\ _ ==> _` mp_tac >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [] >> strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem guarded_frame_reachable_occurrence_annotation:
  !vs C lo stk PG G tn fn inst s.
    vs.vs_allocas = FEMPTY /\
    (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
    inliner_guarded_access lo C vs /\
    guarded_frame_reachable vs C stk PG G tn fn inst s ==>
    ?n a U B HP H.
      occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
      occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s
Proof
  `!vs C stk PG G tn fn inst s.
    guarded_frame_reachable vs C stk PG G tn fn inst s ==>
    !lo P. vs.vs_allocas = FEMPTY /\
      EVERY (fn_ptr_ok P) C.ctx_functions /\ inliner_guarded_access lo C vs ==>
    ?n a U B HP H.
      occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
      occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s`
    suffices_by metis_tac[] >>
  ho_match_mp_tac guarded_frame_reachable_strongind >> rpt conj_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume guarded_frame_reachable_occurrence_annotation[entry]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qexistsl [`1`, `0`, `[]`, `FEMPTY`, `[]`, `FEMPTY`] >>
  conj_tac >- (irule occ_frame_reachable_entry >> metis_tac[]) >>
  drule ptrDisciplineEmptyTaintTheory.enters_block_allocas >>
  simp[inl_entry_occurrence_annotation]
QED

Resume guarded_frame_reachable_occurrence_annotation[next]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`lo`, `P`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl [`n`, `a`, `U`, `occurrence_sites_step a B inst s'`, `HP`,
            `occurrence_step a HP H inst s'`] >>
  conj_tac >- (irule occ_frame_reachable_next >> metis_tac[]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule o1LowerDloadGhostTheory.frame_reachable_prov_support >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  `?bb. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions` by
    (qpat_x_assum `active_inst fn inst s` mp_tac >>
     rewrite_tac[active_inst_def] >> strip_tac >> qexists_tac `bb` >>
     simp[] >>
     qpat_x_assum `EL _ _ = inst` (SUBST1_TAC o SYM) >> simp[EL_MEM]) >>
  `inst.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n s.vs_fmp` by
    (strip_tac >>
     `MEM inst (fn_insts fn)` by
       (simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
        qexists_tac `bb` >> simp[]) >>
     `ctx_has_dalloca C` by
       (simp[ctx_has_dalloca_def, EXISTS_MEM] >>
        qexists_tac `fn` >> simp[] >> qexists_tac `inst` >> simp[]) >>
     `allocas_below_fmp s` by
       (qpat_x_assum `inliner_guarded_access _ _ _`
          (strip_assume_tac o REWRITE_RULE [inliner_guarded_access_def]) >>
        first_x_assum drule >> simp[]) >>
     drule ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >>
     strip_tac >>
     gvs[dyn_floor_def, allocas_below_fmp_def]) >>
  `(inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) ==>
   !o1 o2. inst.inst_operands = [o1; o2] ==>
     op_prov G o1 = NONE \/ op_prov G o2 = NONE` by
    (rpt strip_tac >>
     `affine_pointer_ops fn (ptr_roots P fn)` by
       (fs[EVERY_MEM, fn_ptr_ok_def] >> metis_tac[]) >>
     qpat_x_assum `affine_pointer_ops _ _`
       (mp_tac o SRULE [pointerConfinedDefsTheory.affine_pointer_ops_def,
                        LET_THM, GSYM fn_pv_def]) >>
     disch_then (qspecl_then [`bb`, `inst`, `o1`, `o2`] mp_tac) >> simp[] >>
     Cases_on `o1` >> Cases_on `o2` >>
     gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF] >> metis_tac[]) >>
  irule occurrence_annotation_next >> metis_tac[]
QED

Resume guarded_frame_reachable_occurrence_annotation[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`lo`, `P`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl [`n`, `a`, `U`, `B`, `HP`, `entry_prov fn s' H`] >>
  conj_tac >- (irule occ_frame_reachable_block >> metis_tac[]) >>
  irule occurrence_annotation_block >> metis_tac[]
QED

Resume guarded_frame_reachable_occurrence_annotation[call]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`lo`, `P`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl [`SUC n`, `n`, `<| of_owner := a; of_prov := H; of_params := HP |> :: U`,
            `B`, `MAP (op_prov H) ops`, `FEMPTY`] >>
  conj_tac >- (irule occ_frame_reachable_call >> metis_tac[]) >>
  irule occurrence_annotation_call >> metis_tac[]
QED

Resume guarded_frame_reachable_occurrence_annotation[ret]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`lo`, `P`] mp_tac) >> simp[] >> strip_tac >>
  drule occ_frame_reachable_stack_length >> Cases_on `U` >> simp[] >> strip_tac >>
  rename1 `LENGTH U = LENGTH stk` >>
  rename1 `occurrence_annotation_ok _ n a (u::U) B HP H _ _ _ _` >>
  qexistsl [`n`, `u.of_owner`, `U`, `DRESTRICT B {id | FST id <> a}`,
            `u.of_params`, `DRESTRICT u.of_prov (COMPL (set f.cf_inst.inst_outputs))`] >>
  conj_tac >- (irule occ_frame_reachable_ret >> metis_tac[]) >>
  irule (INST_TYPE [alpha |-> ``:string``] occurrence_annotation_return) >>
  metis_tac[]
QED

Finalise guarded_frame_reachable_occurrence_annotation

Definition inliner_guarded_final_taint_at_def:
  inliner_guarded_final_taint_at retaint vs C t tt R <=>
    ?stk PG G tn fn inst s fuel.
      inliner_checked_reachable_at retaint vs C stk PG G tn fn inst s /\
       inliner_headroom_at C s /\
      active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
      step_inst fuel C inst s = Halt t /\
      tt = mode_step_taint retaint inst s t tn /\ R = ret_taint tn inst s
End

Definition inliner_guarded_final_taint_f_def:
  inliner_guarded_final_taint = inliner_guarded_final_taint_at F
End

Theorem inliner_guarded_final_taint_def =
  PURE_REWRITE_RULE [GSYM inliner_guarded_final_taint_f_def, GSYM inliner_checked_reachable_f_def, mode_step_taint_false]
    (Q.INST [`retaint` |-> `F`] (SPEC_ALL inliner_guarded_final_taint_at_def))

Definition inliner_guarded_taint_at_def:
  inliner_guarded_taint_at retaint D C vs <=>
    (!stk PG G tn fn inst s fuel t.
       inliner_checked_reachable_at retaint vs C stk PG G tn fn inst s /\
       inliner_headroom_at C s /\
       active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
       step_inst fuel C inst s = OK t /\ LENGTH s.vs_requests < LENGTH t.vs_requests ==>
       tn.t_stor SUBSET
         D.d_stor s.vs_call_ctx.cc_address
           (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
       tn.t_trans SUBSET
         D.d_trans s.vs_call_ctx.cc_address
           (s.vs_transient s.vs_call_ctx.cc_address)) /\
    (!t tt R.
       inliner_guarded_final_taint_at retaint vs C t tt R ==>
       tt.t_stor SUBSET
         D.d_stor t.vs_call_ctx.cc_address
           (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
       tt.t_trans SUBSET
         D.d_trans t.vs_call_ctx.cc_address
           (t.vs_transient t.vs_call_ctx.cc_address) /\
       tt.t_imm SUBSET D.d_imm t.vs_immutables /\
       R SUBSET D.d_ret t.vs_returndata)
End

Definition inliner_guarded_taint_f_def:
  inliner_guarded_taint = inliner_guarded_taint_at F
End

Theorem inliner_guarded_taint_def =
  PURE_REWRITE_RULE [GSYM inliner_guarded_taint_f_def, GSYM inliner_checked_reachable_f_def, GSYM inliner_guarded_final_taint_f_def]
    (Q.INST [`retaint` |-> `F`] (SPEC_ALL inliner_guarded_taint_at_def))

Definition inliner_guarded_site_inv_at_def:
  inliner_guarded_site_inv_at retaint D C vs ist <=>
    inliner_shape_ok C /\ reserved_intervals_wf C.ctx_global_reserved /\
    (?name fn lbl. C.ctx_entry = SOME name /\
         lookup_function name C.ctx_functions = SOME fn /\
         fn_entry_label fn = SOME lbl) /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    (?lo. fixed_region_reserved lo C /\ inliner_guarded_access_at retaint lo C vs) /\
    inliner_guarded_taint_at retaint D C vs /\ fmp_free_ctx C /\
    (!stk PG G tn fn inst s.
       guarded_frame_reachable_at retaint vs C stk PG G tn fn inst s ==>
       s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp) /\
    (!stk PG G tn fn inst s.
       inliner_checked_reachable_at retaint vs C stk PG G tn fn inst s /\ inliner_headroom_at C s ==>
       inst_mem_ok_in_fn fn inst s /\
       (inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
        cut_safe_decode_read_at fn inst s) /\ dload_offset_ok C fn inst s) /\
    (?P W. (!nm. W nm SUBSET P nm) /\
           EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
             C.ctx_functions /\ inline_ptr_ok P W (reachable_ctx C)) /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
      (reachable_ctx C).ctx_functions /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    inliner_site_fresh C ist
End

Definition inliner_guarded_site_inv_f_def:
  inliner_guarded_site_inv = inliner_guarded_site_inv_at F
End

Theorem inliner_guarded_site_inv_def =
  PURE_REWRITE_RULE [GSYM inliner_guarded_site_inv_f_def, GSYM inliner_guarded_access_f_def, GSYM inliner_guarded_taint_f_def, GSYM guarded_frame_reachable_f_def, GSYM inliner_checked_reachable_f_def]
    (Q.INST [`retaint` |-> `F`] (SPEC_ALL inliner_guarded_site_inv_at_def))

Theorem inliner_guarded_shape_ptr:
  inliner_guarded_site_inv D C vs ist ==>
  inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)
Proof
  simp[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]
QED

Theorem inliner_site_inv_guarded:
  !D C vs ist.
    inliner_site_inv D C vs ist ==> inliner_guarded_site_inv D C vs ist
Proof
  rpt gen_tac >> strip_tac >> drule_then assume_tac inliner_site_inv_wf >>
  fs[inliner_site_inv_def, mem_inv_raw_reachable] >>
  `inliner_guarded_access lo C vs` by metis_tac[inliner_guarded_access_from_discipline] >>
  `!stk PG G tn fn inst s.
     guarded_frame_reachable vs C stk PG G tn fn inst s ==>
     s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp` by
    (rpt gen_tac >> strip_tac >>
     drule_then assume_tac guarded_frame_reachable_plain >>
     drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
     fs[raw_mem_ok_def] >> metis_tac[]) >>
  `!stk PG G tn fn inst s.
     inliner_checked_reachable vs C stk PG G tn fn inst s /\ inliner_headroom_at C s ==>
     inst_mem_ok_in_fn fn inst s /\
     (inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
      cut_safe_decode_read_at fn inst s) /\ dload_offset_ok C fn inst s` by
    (rpt gen_tac >> strip_tac >>
     drule_then assume_tac inliner_checked_reachable_guarded >>
     drule_then assume_tac guarded_frame_reachable_plain >>
     drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
     fs[raw_mem_ok_def] >> metis_tac[]) >>
  `inliner_guarded_taint D C vs` by
    (fs[taint_within_def] >> simp[inliner_guarded_taint_def] >> conj_tac
     >- metis_tac[inliner_checked_reachable_guarded, guarded_frame_reachable_plain]
     >> rpt gen_tac >> strip_tac >>
     `final_taint F vs C t tt R` by
       (fs[inliner_guarded_final_taint_def, final_taint_def] >>
        metis_tac[inliner_checked_reachable_guarded, guarded_frame_reachable_plain]) >>
     metis_tac[]) >>
  simp[inliner_guarded_site_inv_def] >> metis_tac[]
QED

Theorem inliner_nonwindow_checked_reach:
  frame_reachable F vs C stk PG G tn fn inst s /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\
  inst.inst_opcode <> NOP ==>
  frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~cut_safe_decode_stop G tn fn s
Proof
  strip_tac >> drule_all frame_reachable_while_not_decode_stop >> strip_tac >>
  conj_tac
  >- (drule inl_reach_strengthen >> disch_then irule >>
      simp[cut_safe_decode_stop_def]) >>
  simp[cut_safe_decode_stop_def]
QED

Triviality inl_decode_tail_no_memory:
  active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
       lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
  pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s ==>
  inst_mem_below_frontiers inst s
Proof
  simp[active_inst_def] >> strip_tac >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >> gvs[] >>
  `get_instruction bb s.vs_inst_idx = SOME (EL s.vs_inst_idx bb.bb_instructions)` by
    simp[get_instruction_def] >>
  drule_all_then (strip_assume_tac o CONJUNCT1) decodeStopReachTheory.decode_pure_window >>
  gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  gvs[inst_mem_below_frontiers_def, source_memory_read_ranges_def,
      codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem inliner_guarded_site_inv_full:
  !D C vs ist.
    inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ inliner_headroom_ok vs C ==>
    inliner_site_inv D C vs ist
Proof
  rpt gen_tac >> strip_tac >> fs[inliner_guarded_site_inv_def] >>
  rename1 `lookup_function name C.ctx_functions = SOME entry_fn` >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `!stk PG G tn fn inst s. frame_reachable F vs C stk PG G tn fn inst s ==>
     guarded_frame_reachable vs C stk PG G tn fn inst s` by
    metis_tac[frame_reachable_guarded] >>
  `!a b c d f i s.
     frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
       vs C a b c d f i s ==>
     inliner_checked_reachable vs C a b c d f i s /\ inliner_headroom_at C s` by
    metis_tac[inliner_checked_reachable_from_fits] >>
  `ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
     !stk PG G tn fn inst s.
       frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
         vs C stk PG G tn fn inst s /\ ~cut_safe_decode_stop G tn fn s ==>
       ptr_state_ok lo G tn fn inst s` by
    (fs[inliner_guarded_access_def] >>
     simp[ptr_discipline_def, ptr_state_ok_def, inliner_uncut_rfp_checked_def] >>
     rpt conj_tac
     >- (qexists_tac `P` >> simp[] >>
         rpt gen_tac >> strip_tac >>
         rename1 `frame_reachable_while F _ vs C stk PG G tn func inst s` >>
         drule_then assume_tac frame_reachable_while_unrestricted >>
         `frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
            vs C stk PG G tn func inst s` by
           (drule inl_reach_strengthen >> disch_then irule >>
            simp[cut_safe_decode_stop_def]) >>
         Cases_on `decode_stop G tn func s` >> metis_tac[cut_safe_decode_stop_def])
     >- (rpt gen_tac >> strip_tac >>
         drule_then assume_tac frame_reachable_while_unrestricted >> metis_tac[]) >>
     rpt gen_tac >> strip_tac >>
     drule_then assume_tac frame_reachable_while_unrestricted >> metis_tac[]) >>
  `!fn inst s. raw_reachable vs C fn inst s ==>
      raw_mem_ok C fn inst s /\ dload_offset_ok C fn inst s /\
      (inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
       cut_safe_decode_read_at fn inst s)` by
    (rpt gen_tac >> strip_tac >> drule ptr_raw_reachable_frame >> strip_tac >>
     `guarded_frame_reachable vs C stk PG G tn fn inst s` by metis_tac[] >>
     drule_then strip_assume_tac guarded_frame_reachable_members >>
     `inst_mem_ok_in_fn fn inst s /\
      (inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
       cut_safe_decode_read_at fn inst s)` by
       (drule frame_reachable_until_decode >> disch_then (DISJ_CASES_THEN strip_assume_tac)
        >- (drule inl_reach_strengthen >>
            disch_then (qspec_then `\G tn fn inst s. ~cut_safe_decode_stop G tn fn s` mp_tac) >>
            impl_tac >- simp[cut_safe_decode_stop_def] >> metis_tac[]) >>
        `inst_mem_below_frontiers inst s` by metis_tac[inl_decode_tail_no_memory] >>
        simp[inst_mem_ok_in_fn_def]) >>
     `dload_offset_ok C fn inst s` by
       (Cases_on `inst.inst_opcode = DLOAD \/ inst.inst_opcode = DLOADBYTES` >>
        fs[dload_offset_ok_def] >>
        drule inliner_nonwindow_checked_reach >>
        fs[pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
     fs[raw_mem_ok_def, inlined_dallocas_fit_def] >> metis_tac[]) >>
  `taint_within F D C vs` by
    (fs[inliner_guarded_taint_def] >> simp[taint_within_def] >> conj_tac
     >- (rpt gen_tac >> strip_tac >>
         drule_all_then assume_tac ld_request_growth_external >>
         drule inliner_nonwindow_checked_reach >>
         fs[pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
     rpt gen_tac >> strip_tac >>
     `inliner_guarded_final_taint vs C s_h tn R` by
       (fs[final_taint_def, inliner_guarded_final_taint_def] >>
        drule_then assume_tac step_inst_halt_opcodes >>
        drule inliner_nonwindow_checked_reach >>
        fs[pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
     metis_tac[]) >>
  simp[inliner_site_inv_def, mem_inv_raw_reachable] >> metis_tac[]
QED

Theorem inl_noninvoke_fmp_step:
  pre_fmp_opcode i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  dalloca_no_wrap i s /\ step_inst fuel C i s = OK t ==>
  w2n s.vs_fmp <= w2n t.vs_fmp
Proof
  strip_tac >>
  `step_inst_base i s = OK t` by metis_tac[step_inst_non_invoke] >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
      gvs[dalloca_no_wrap_def] >>
      simp[update_var_def, word_add_n2w, w2n_n2w, w2n_add_2]) >>
  `t.vs_fmp = s.vs_fmp` by
    (irule taintAgreeTheory.step_inst_base_OK_fmp_frame >> qexists_tac `i` >> fs[fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
  simp[]
QED

Theorem inl_active_pre_fmp:
  fmp_free_ctx C /\ MEM fn C.ctx_functions /\ active_inst fn i s ==>
  pre_fmp_opcode i.inst_opcode \/ i.inst_opcode = SETFMP
Proof
  simp[fmp_free_ctx_def, EVERY_MEM] >>
  metis_tac[active_inst_mem_fn_insts,
            fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_opcode]
QED

Theorem guarded_pre_fmp_step:
  pre_fmp_opcode i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  inliner_allocation_fits vs C i s /\ step_inst fuel C i s = OK t ==>
  w2n s.vs_fmp <= w2n t.vs_fmp
Proof
  simp[inliner_allocation_fits_def] >> metis_tac[inl_noninvoke_fmp_step]
QED

Theorem inl_guarded_active_pre_fmp:
  guarded_frame_reachable vs C stk PG G tn fn i s /\ fmp_free_ctx C ==>
  pre_fmp_opcode i.inst_opcode \/ i.inst_opcode = SETFMP
Proof
  strip_tac >> drule_then strip_assume_tac guarded_frame_reachable_members >>
  metis_tac[inl_active_pre_fmp]
QED
