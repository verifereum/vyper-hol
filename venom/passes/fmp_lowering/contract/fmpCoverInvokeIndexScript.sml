(* INVOKE identity at its post-restore control position. *)
Theory fmpCoverInvokeIndex
Ancestors
  lowerDloadPtrRawReachable[qualified] venomWf[qualified] venomExecProps[qualified]
  venomPassDispatcher contextCodegenRel
  fmpStageControl fmpStageFmpStepsInvokePosition fmpLowerDefs
  fmpStageRel fmpStepRewrite venomInst venomFnInstsProofs o1PassContract
  finite_map list rich_list arithmetic

Theorem fmp_stage_invoke_inst:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode = INVOKE ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn)

          (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
             (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
                NONE => NONE
              | SOME labels =>
                  if MEM lbl labels then
                    SOME (lbl,
                      if fn_entry_label fn = SOME lbl then
                        LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                                       bb.bb_instructions)
                      else phi_prefix_length bb.bb_instructions)
                  else NONE)
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions idx +
    (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) <
      LENGTH bb'.bb_instructions /\
    (EL (fmp_stage_tidx (fmp_stage_plan infos ctx fn)

          (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
             (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
                NONE => NONE
              | SOME labels =>
                  if MEM lbl labels then
                    SOME (lbl,
                      if fn_entry_label fn = SOME lbl then
                        LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                                       bb.bb_instructions)
                      else phi_prefix_length bb.bb_instructions)
                  else NONE)
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions idx +
         (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0))
       bb'.bb_instructions).inst_opcode = INVOKE /\
    (EL (fmp_stage_tidx (fmp_stage_plan infos ctx fn)

          (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
             (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
                NONE => NONE
              | SOME labels =>
                  if MEM lbl labels then
                    SOME (lbl,
                      if fn_entry_label fn = SOME lbl then
                        LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                                       bb.bb_instructions)
                      else phi_prefix_length bb.bb_instructions)
                  else NONE)
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions idx +
         (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0))
       bb'.bb_instructions).inst_id = (EL idx bb.bb_instructions).inst_id
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `fmp_stage_tidx plan root lbl bb.bb_instructions idx` >>
  `fmp_stage_tidx plan root lbl bb.bb_instructions idx =
    fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx` by
    (Cases_on `fmp_stage_root infos ctx fn`
     >- simp[Abbr `root`, fmp_stage_root_at_def, fmp_stage_roots_def,
             alistTheory.ALOOKUP_def] >>
     Cases_on `fn_is_context_entry ctx fn`
     >- (drule_all fmp_control_source_root >>
         disch_then (qspec_then `infos` SUBST1_TAC) >> simp[Abbr `root`] >>
         Cases_on `FLOOKUP infos fn.fn_name` >> fs[fmp_stage_root_def] >>
         rename1 `FLOOKUP infos fn.fn_name = SOME info` >>
         Cases_on `fn.fn_fmp_signature` >> Cases_on `info.fi_needs_fmp` >>
         fs[fmp_stage_root_def, AllCaseEqs()] >>
         Cases_on `split_fmp_entry fn` >> gvs[AllCaseEqs()] >>
         Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >> gvs[] >>
         rw[]) >>
     simp[Abbr `root`, fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
     PairCases_on `x` >> Cases_on `lbl = x0` >>
     simp[fmp_stage_tidx_def, alistTheory.ALOOKUP_def]) >>
  drule_all fmp_stage_invoke_at >> strip_tac >>
  qexists_tac `bb'` >> gvs[Abbr `plan`] >>
  drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[]
QED

Theorem fmp_frame_invoke_at:
  wf_function fn /\ active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t ==>
  ?j. active_inst fn' j t /\ j.inst_opcode = INVOKE /\ j.inst_id = inst.inst_id
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[venomWfTheory.wf_function_def] >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  fs[get_instruction_def, AllCaseEqs()] >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ T _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_frame_rel_def] >> strip_tac >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by simp[] >>
  `?target j.
    lookup_block s.vs_current_bb fn'.fn_blocks = SOME target /\
    j = t.vs_inst_idx /\ j < LENGTH target.bb_instructions /\
    (EL j target.bb_instructions).inst_opcode = INVOKE /\
    (EL j target.bb_instructions).inst_id = inst.inst_id` by
    (drule_all fmp_stage_invoke_at >> strip_tac >>
     qexistsl_tac [`bb'`, `j`] >> simp[] >>
     drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[]) >>
  `MEM target fn'.fn_blocks /\ target.bb_label = t.vs_current_bb` by
    metis_tac[venomExecPropsTheory.lookup_block_MEM, venomExecPropsTheory.lookup_block_label] >>
  qexists_tac `EL j target.bb_instructions` >>
  simp[active_inst_def] >> qexists_tac `target` >> gvs[]
QED
