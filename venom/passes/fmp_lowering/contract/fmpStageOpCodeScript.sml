Theory fmpStageOpCode
Ancestors
  fmpStageTermSimJump fmpStageControl fmpStageOpBase fmpStageRel
  ptrStaticDiscipline ptrDiscipline o1PassContract contextCodegenRel
  venomWf fmpReclaimDefs fmpAnalysisDefs venomExecProofs
  venomExecSemantics venomState venomInst list rich_list fmpLowerDefs
  fmpStageFmpStepsInvokePosition fmpStepReclaim fmpRestoreErase fmpRestoreCheck

(* Why: the row-3 facts the step proofs use about the active instruction. *)
Theorem fmp_stage_active_facts:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s ==>
  (pre_fmp_opcode inst.inst_opcode \/ (inst.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn)) /\
  inst.inst_opcode <> ALLOCA /\
  inst.inst_opcode <> MEMTOP /\
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       s.vs_inst_idx < LENGTH bb.bb_instructions /\
       inst = EL s.vs_inst_idx bb.bb_instructions
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `fn_static_ptr_ok P fn` by gvs[EVERY_MEM] >>
  `pre_fmp_opcode inst.inst_opcode \/ inst.inst_opcode = SETFMP` by
    (fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, LET_THM, EVERY_MEM] >>
     qpat_assum `!i. MEM i (fn_insts fn) ==> _ \/ _`
       (qspec_then `inst` mp_tac) >> simp[] >> metis_tac[]) >>
  `inst.inst_opcode <> MEMTOP` by
    (strip_tac >>
     qpat_assum `fn_static_ptr_ok P fn`
       (mp_tac o Q.SPEC `inst` o CONJUNCT1 o REWRITE_RULE [fn_static_ptr_ok_def]) >>
     simp[]) >>
  gvs[EVERY_MEM, active_inst_def] >> qexists_tac `bb` >> simp[] >>
  irule MEM_lookup_block >>
  gvs[o1_fn_shape_def, wf_function_def, fn_labels_def]
QED

Triviality fmp_context_root_prefix_opcode:
  fn_is_context_entry ctx fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  split_fmp_entry fn = SOME layout /\
  j < (if fn_entry_label fn = SOME lbl then
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
       else phi_prefix_length bb.bb_instructions) ==>
  j < LENGTH bb.bb_instructions /\
  (is_param_opcode (EL j bb.bb_instructions).inst_opcode \/
   (EL j bb.bb_instructions).inst_opcode = PHI)
Proof
  strip_tac >>
  Cases_on `fn_entry_label fn = SOME lbl` >> fs[]
  >- (Cases_on `layout` >>
      drule_all fmp_control_entry_prefix >> strip_tac >>
      fs[EL_APPEND1, EVERY_EL] >> decide_tac) >>
  conj_tac
  >- (irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
      goal_assum (drule_at Any) >> simp[phi_prefix_length_le]) >>
  metis_tac[phi_prefix_length_el_phi]
QED

Theorem fmp_stage_kept_inst_at:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  bb_well_formed bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode <> DALLOCA /\
  (EL idx bb.bb_instructions).inst_opcode <> INVOKE /\
  (EL idx bb.bb_instructions).inst_opcode <> RETPC_PARAM /\
  pre_fmp_opcode (EL idx bb.bb_instructions).inst_opcode ==>
  ?bb' j.
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    j = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
          (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx +
        (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) /\
    j < LENGTH bb'.bb_instructions /\
    EL j bb'.bb_instructions = EL idx bb.bb_instructions
Proof
  strip_tac >>
  `~MEM (EL idx bb.bb_instructions).inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by simp[] >>
  drule_all (SIMP_RULE bool_ss []
    (Q.INST [`inst` |-> `EL idx bb.bb_instructions`] fmp_stage_kept_inst)) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `EL physical bb'.bb_instructions` >>
  qexistsl_tac [`bb'`, `physical`] >> simp[] >>
  qunabbrev_tac `physical` >>
  qabbrev_tac `i = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (if fn_is_context_entry ctx fn then NONE else fmp_stage_root infos ctx fn)
    lbl bb.bb_instructions idx +
    (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0)` >>
  reverse (Cases_on `fn_is_context_entry ctx fn`)
  >- (Cases_on `fmp_stage_root infos ctx fn`
      >- gvs[Abbr `i`, fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
              alistTheory.ALOOKUP_def] >>
      rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
      Cases_on `lbl = root0` >>
      gvs[Abbr `i`, fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
          alistTheory.ALOOKUP_def]) >>
  drule_all (Q.INST [`infos` |-> `infos`] fmp_control_source_root) >> strip_tac >> fs[] >>
  Cases_on `fn.fn_fmp_signature = NONE /\
            (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
             info.fi_needs_fmp /\ fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
             MEM lbl labels)`
  >- (pop_assum strip_assume_tac >>
      `?layout. split_fmp_entry fn = SOME layout` by
        (drule_all fmp_stage_root_exists >>
         simp[fmp_stage_root_def, AllCaseEqs()] >> metis_tac[]) >>
      pop_assum strip_assume_tac >>
      `?i ls. FLOOKUP infos fn.fn_name = SOME i /\ i.fi_needs_fmp /\
               fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME ls /\ MEM lbl ls` by metis_tac[] >>
      fs[] >>
      qabbrev_tac `rp = if fn_entry_label fn = SOME lbl then
        LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions)
        else phi_prefix_length bb.bb_instructions` >>
      `!j. j < rp ==> j < LENGTH bb.bb_instructions /\
        (is_param_opcode (EL j bb.bb_instructions).inst_opcode \/
         (EL j bb.bb_instructions).inst_opcode = PHI)` by
        (rpt gen_tac >> strip_tac >> irule fmp_context_root_prefix_opcode >>
         simp[GSYM markerTheory.Abbrev_def] >> metis_tac[]) >>
      Cases_on `rp <= idx`
      >- (`rp <= fmp_erased_index bb.bb_instructions idx` by
           (`rp <= LENGTH bb.bb_instructions` by
              (spose_not_then assume_tac >>
               qpat_assum `!j. j < rp ==> _`
                 (qspec_then `LENGTH bb.bb_instructions` mp_tac) >> simp[]) >>
            `EVERY (\i. i.inst_opcode <> SETFMP) (TAKE rp bb.bb_instructions)` by
              (simp[EVERY_EL, LENGTH_TAKE_EQ] >> rpt strip_tac >>
               `EL n (TAKE rp bb.bb_instructions) = EL n bb.bb_instructions` by
                 simp[EL_TAKE] >>
               qpat_assum `!j. j < rp ==> _` (qspec_then `n` mp_tac) >>
               gvs[is_param_opcode_iff]) >>
            drule fmpRestoreErasePlanTheory.fmp_erased_index_kept_prefix >>
            disch_then (qspecl_then [`DROP rp bb.bb_instructions`, `idx`] mp_tac) >>
            simp[LENGTH_TAKE_EQ]) >>
          `fmp_erased_index bb.bb_instructions idx <= i` by
            (simp[Abbr `i`, fmp_erased_index_def] >>
             irule arithmeticTheory.LESS_EQ_TRANS >>
             qexists_tac `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl
               bb.bb_instructions idx` >>
             simp[fmp_control_tidx_lower]) >>
          `rp <= i` by decide_tac >>
          simp[Abbr `i`, fmp_stage_tidx_def] >> decide_tac) >>
      `!j. j <= idx ==> (lbl,j) NOTIN FDOM (fmp_stage_plan infos ctx fn) /\
        (EL j bb.bb_instructions).inst_opcode <> SETFMP /\
        (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
        (rpt gen_tac >> strip_tac >>
         `j < rp` by decide_tac >>
         `j < LENGTH bb.bb_instructions /\
           (is_param_opcode (EL j bb.bb_instructions).inst_opcode \/
            (EL j bb.bb_instructions).inst_opcode = PHI)` by
           (qpat_assum `!j. j < rp ==> _` (qspec_then `j` mp_tac) >> simp[]) >>
         `(lbl,j) NOTIN FDOM (fmp_stage_plan infos ctx fn)` by
           (strip_tac >>
            mp_tac (Q.INST [`lbl` |-> `lbl`, `idx` |-> `j`, `infos` |-> `infos`,
                            `ctx` |-> `ctx`, `fn` |-> `fn`, `bb` |-> `bb`]
                       fmp_stage_plan_point) >> simp[] >> strip_tac >>
            drule fmp_reclaim_point_not_prefix >> fs[is_param_opcode_iff]) >>
         fs[is_param_opcode_iff]) >>
      `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions idx = idx` by
        (irule fmp_control_tidx_unexpanded >> simp[] >> metis_tac[arithmeticTheory.LESS_EQ]) >>
      `(lbl,idx) NOTIN FDOM (fmp_stage_plan infos ctx fn)` by simp[] >>
      fs[Abbr `i`, fmp_stage_tidx_def]) >>
  Cases_on `fn.fn_fmp_signature = NONE` >> fs[Abbr `i`, fmp_stage_tidx_def] >>
  `~(?info labels. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
      fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\ MEM lbl labels)` by metis_tac[] >>
  qpat_assum `~(?info labels. _)` (fn th => rewrite_tac[EQF_INTRO th]) >>
  simp[]
QED

(* Why: a kept instruction runs at the control map's index on the target,
   past its point's restore when that has run; an unrestored point is no
   reclaim point (fmp_stage_plan_point), so it has no restore. *)
Theorem fmp_stage_target_inst_from_layout:
  wf_function fn /\ pre_fmp_opcode inst.inst_opcode /\ active_inst fn inst s /\
  ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM] /\
  (~restored ==> ~is_terminator inst.inst_opcode) /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  active_inst fn' inst t
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        inst = EL s.vs_inst_idx bb.bb_instructions` by
    (gvs[active_inst_def] >> qexists_tac `bb` >> simp[] >>
     irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  `bb_well_formed bb` by
    (drule lookup_block_MEM >> fs[wf_function_def, EVERY_MEM]) >>
  gvs[fmp_stage_rel_def, fmp_frame_rel_def] >>
  drule_all fmp_stage_kept_inst_at >> strip_tac >>
  simp[active_inst_def] >> qexists_tac `bb'` >>
  imp_res_tac lookup_block_MEM >> imp_res_tac lookup_block_label >>
  Cases_on `restored` >> gvs[] >>
  Cases_on `(s.vs_current_bb,s.vs_inst_idx) IN
            FDOM (fmp_stage_plan infos ctx fn)` >> gvs[] >>
  drule_all fmp_stage_plan_point >>
  gvs[fmp_is_reclaim_point_def, fmp_callee_info_def,
      fmp_invoke_target_def] >>
  rpt strip_tac >> gvs[is_terminator_def]
QED

Theorem fmp_stage_target_inst:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM; SETFMP] /\
  (~restored ==> ~is_terminator inst.inst_opcode) /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  active_inst fn' inst t
Proof
  strip_tac >> drule_all fmp_stage_active_facts >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  mp_tac (Q.INST [`D` |-> `D`, `C'` |-> `C'`, `sm` |-> `sm`,
                  `fmp0` |-> `fmp0`, `raw0` |-> `raw0`, `eom` |-> `eom`,
                  `restored` |-> `restored`, `stk` |-> `stk`,
                  `PG` |-> `PG`, `G` |-> `G`, `tn` |-> `tn`,
                  `fn` |-> `fn`, `s` |-> `s`, `lo` |-> `lo`, `ts` |-> `ts`,
                  `fn'` |-> `fn'`, `inst` |-> `inst`, `t` |-> `t`]
             fmp_stage_target_inst_from_layout) >>
  fs[MEM]
QED

(* Why: an ordinary instruction's local result gives the relation at the
   next index (fmp_stage_op_frame); halts and aborts pass through. *)
(* Why: as for halts, with fmp_stage_jump_result. *)
Theorem fmp_stage_jump_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  step_inst k C inst s = r /\ terminates r ==>
  ?lbl inst'.
    r = OK (jump_to lbl s) /\ active_inst fn' inst' t /\
    !k'. step_inst k' C' inst' t = OK (jump_to lbl t)
Proof
  strip_tac >>
  `~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM; SETFMP]` by gvs[] >>
  `~T ==> ~is_terminator inst.inst_opcode` by simp[] >>
  drule_all fmp_stage_target_inst >> strip_tac >>
  drule_all fmp_stage_jump_result >> strip_tac >> metis_tac[]
QED
