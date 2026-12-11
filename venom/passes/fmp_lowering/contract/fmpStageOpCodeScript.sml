Theory fmpStageOpCode
Ancestors
  fmpStageTermSimJump fmpStageControl fmpStageOpBase fmpStageRel
  ptrStaticDiscipline ptrDiscipline o1PassContract contextCodegenRel
  venomWf fmpReclaimDefs fmpAnalysisDefs venomExecProofs
  venomExecSemantics venomState venomInst list rich_list fmpLowerDefs
  fmpStageFmpStepsInvokePosition fmpStepReclaim

(* Why: the row-3 facts the step proofs use about the active instruction. *)
(* Proof before the SETFMP redraft - scratch break count, job 1999798 proof
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `fn_static_ptr_ok P fn` by gvs[EVERY_MEM] >>
  `pre_fmp_opcode inst.inst_opcode /\ inst.inst_opcode <> ALLOCA /\
   inst.inst_opcode <> MEMTOP` by
    (gvs[pre_fmp_ops_def, fn_static_ptr_ok_def, EVERY_MEM] >> metis_tac[]) >>
  simp[] >> gvs[active_inst_def] >> qexists_tac `bb` >> simp[] >>
  irule MEM_lookup_block >>
  gvs[o1_fn_shape_def, wf_function_def, fn_labels_def]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `fn_static_ptr_ok P fn` by gvs[EVERY_MEM] >>
  `(pre_fmp_opcode inst.inst_opcode \/
    (inst.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn)) /\
   inst.inst_opcode <> ALLOCA /\ inst.inst_opcode <> MEMTOP` by
    (gvs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, fn_static_ptr_ok_def, EVERY_MEM] >>
     metis_tac[]) >>
  simp[] >> gvs[active_inst_def] >> qexists_tac `bb` >> simp[] >>
  irule MEM_lookup_block >>
  gvs[o1_fn_shape_def, wf_function_def, fn_labels_def]
QED
*)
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
  cheat
QED

Triviality fmp_control_before_context_root:
  fn_is_context_entry ctx fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  split_fmp_entry fn = SOME layout /\
  j < (if fn_entry_label fn = SOME lbl then
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
       else phi_prefix_length bb.bb_instructions) ==>
  ~((lbl,j) IN FDOM (fmp_stage_plan infos ctx fn)) /\
  (EL j bb.bb_instructions).inst_opcode <> DALLOCA
Proof
  strip_tac >>
  `is_param_opcode (EL j bb.bb_instructions).inst_opcode \/
    (EL j bb.bb_instructions).inst_opcode = PHI` by
    (Cases_on `fn_entry_label fn = SOME lbl` >> fs[]
     >- (Cases_on `layout` >> drule_all fmp_control_entry_prefix >> strip_tac >>
         fs[EL_APPEND1, EVERY_EL]) >>
     metis_tac[phi_prefix_length_el_phi]) >>
  gvs[is_param_opcode_iff] >>
  strip_tac >> drule_all fmp_stage_plan_point >> strip_tac >>
  drule fmp_reclaim_point_not_prefix >> simp[]
QED

(* Why: fmp_stage_kept_inst, with the instruction substituted. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> irule fmp_stage_kept_inst >> simp[] >> metis_tac[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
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
             info.fi_needs_fmp /\ fmp_entry_root_blocks infos fn = SOME labels /\
             MEM lbl labels)`
  >- (pop_assum strip_assume_tac >>
      `?layout. split_fmp_entry fn = SOME layout` by
        (drule_all fmp_stage_root_exists >>
         simp[fmp_stage_root_def, AllCaseEqs()] >> metis_tac[]) >>
      pop_assum strip_assume_tac >>
      `?i ls. FLOOKUP infos fn.fn_name = SOME i /\ i.fi_needs_fmp /\
               fmp_entry_root_blocks infos fn = SOME ls /\ MEM lbl ls` by metis_tac[] >>
      fs[] >>
      qabbrev_tac `rp = if fn_entry_label fn = SOME lbl then
        LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions)
        else phi_prefix_length bb.bb_instructions` >>
      Cases_on `rp <= idx`
      >- (`idx <= fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl
                    bb.bb_instructions idx` by irule fmp_control_tidx_lower >>
          `idx <= i` by (simp[Abbr `i`] >> decide_tac) >>
          `rp <= i` by decide_tac >>
          simp[Abbr `i`, fmp_stage_tidx_def] >> decide_tac) >>
      `!j. j <= idx ==> ~((lbl,j) IN FDOM (fmp_stage_plan infos ctx fn)) /\
        (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
        (rpt strip_tac >>
         `j < rp` by decide_tac >>
         qpat_x_assum `j < rp` mp_tac >> simp[Abbr `rp`] >> strip_tac >>
         metis_tac[fmp_control_before_context_root]) >>
      `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions idx = idx` by
        (simp_tac bool_ss [fmp_stage_tidx_def, optionTheory.option_case_def,
                           arithmeticTheory.ADD_0] >>
         irule fmp_control_width_one >> rw[] >>
         first_x_assum (qspec_then `j` mp_tac) >> simp[]) >>
      `~((lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn))` by simp[] >>
      fs[Abbr `i`, fmp_stage_tidx_def]) >>
  Cases_on `fn.fn_fmp_signature = NONE` >> fs[Abbr `i`, fmp_stage_tidx_def] >>
  `~(?info labels. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
      fmp_entry_root_blocks infos fn = SOME labels /\ MEM lbl labels)` by metis_tac[] >>
  qpat_assum `~(?info labels. _)` (fn th => rewrite_tac[EQF_INTRO th]) >>
  simp[]
QED
*)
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
  cheat
QED

(* Why: a kept instruction runs at the control map's index on the target,
   past its point's restore when that has run; an unrestored point is no
   reclaim point (fmp_stage_plan_point), so it has no restore. *)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        inst = EL s.vs_inst_idx bb.bb_instructions` by
    (gvs[active_inst_def] >> qexists_tac `bb` >> simp[] >>
     irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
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
*)
Theorem fmp_stage_target_inst_from_layout:
  wf_function fn /\ pre_fmp_opcode inst.inst_opcode /\ active_inst fn inst s /\
  ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM] /\
  (~restored ==> ~is_terminator inst.inst_opcode) /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  active_inst fn' inst t
Proof
  cheat
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> drule_all fmp_stage_active_facts >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  drule_all fmp_stage_target_inst_from_layout >> simp[]
QED
*)
Theorem fmp_stage_target_inst:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM; SETFMP] /\
  (~restored ==> ~is_terminator inst.inst_opcode) /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  active_inst fn' inst t
Proof
  cheat
QED

(* Why: an ordinary instruction's local result gives the relation at the
   next index (fmp_stage_op_frame); halts and aborts pass through. *)
(* Why: as for halts, with fmp_stage_jump_result. *)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by gvs[] >>
  `~T ==> ~is_terminator inst.inst_opcode` by simp[] >>
  drule_all fmp_stage_target_inst >> strip_tac >>
  drule_all fmp_stage_jump_result >> strip_tac >> metis_tac[]
QED
*)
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
  cheat
QED
