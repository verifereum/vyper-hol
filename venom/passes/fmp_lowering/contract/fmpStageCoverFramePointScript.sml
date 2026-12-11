(* Shared boundary between coverage and control-transfer simulation.
   Restoring at a control point is a zero-step normalization. *)
Theory fmpStageCoverFramePoint
Ancestors
  fmpStageRelWithMarks
  fmpStageCoverNormalize
  fmpStageBlockSimCode
  fmpCoverInvokeIndex
  fmpStageCoverInv fmpStageCoverMem fmpStageFmpStepsRestoreIdle fmpStageOpBase
  fmpStageControl fmpStageRel lowerDloadPtrRawReachable
  o1ContractSimplifyCfgSrcFrame o1PassLift o1PassContract ptrDiscipline
  contextCodegenRel codegenRel fmpStepLayout fmpReclaimDefs
  analysisSimDefs unitTransformDefs venomExecProofs passSimulationDefs venomExecSemantics venomExecProps venomWf venomState
  venomInst finite_map words list fmpStageFmpStepsEntryState

Theorem fmp_cov_of_point:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel_with_marks D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_cov_stack C' stk ts stk' /\ active_inst fn' ti t ==>
  fmp_cov D C C' vs vs' fmp eom stk' fn' t
Proof
  rpt strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
   !nm f. lookup_function nm C.ctx_functions = SOME f ==> wf_function f` by
    (fs[fmp_stage_ctx_def, o1_run_state_ok_def, o1_initial_state_ok_def,
        o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
     metis_tac[lookup_function_MEM]) >>
  drule_all scfg_frame_reachable_entry_root >> strip_tac >>
  `~s.vs_halted` by
    (drule supply_frame_reach_not_halted >> fs[fn_entry_state_def]) >>
  drule_all fmp_stage_rel_with_marks_imp >> strip_tac >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  drule_all active_inst_block_lookup >> strip_tac >>
  irule fmp_cov_from_endpoint >>
  conj_tac >- (qexists_tac `rpolicy` >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`G`,`PG`,`bb`,`fn`,`inst`,`lo`,`F`,
                `s`,`sm`,`stk`,`tn`,`ts`,`t`] >>
  fs[fmp_target_run_def, run_insts_def, get_instruction_def]
QED

Theorem fmp_cov_of_initial_prefix:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel_with_marks D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
    stk PG G tn fn s lo u ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_cov_stack C' stk ts stk' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
  n <= 1 /\ (!k. fmp_target_run k C' fn.fn_name t n u) /\
  (n = 0 \/ ?id bound runner. get_instruction bb t.vs_inst_idx =
    SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) ==>
  fmp_cov D C C' vs vs' fmp eom stk' fn' t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
   !nm f. lookup_function nm C.ctx_functions = SOME f ==> wf_function f` by
    (fs[fmp_stage_ctx_def, o1_run_state_ok_def, o1_initial_state_ok_def,
        o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
     metis_tac[lookup_function_MEM]) >>
  drule_all scfg_frame_reachable_entry_root >> strip_tac >>
  `~s.vs_halted` by
    (drule supply_frame_reach_not_halted >> fs[fn_entry_state_def]) >>
  `u.vs_current_bb = t.vs_current_bb /\ u.vs_inst_idx = t.vs_inst_idx + n` by
    (Cases_on `n = 0`
     >- (gvs[] >> qpat_assum `!k. fmp_target_run _ _ _ _ _ _`
           (mp_tac o MATCH_MP fmp_target_run_zero o Q.SPEC `0`) >> simp[]) >>
     `n = 1` by decide_tac >> gvs[] >>
     drule_all (Q.INST [`fuel` |-> `0`] fmp_target_run_initial_fmp) >>
     disch_then (strip_assume_tac o REWRITE_RULE [fmp_target_run_def]) >>
     qpat_assum `!k. fmp_target_run _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_target_run_def] o Q.SPEC `0`) >>
     gvs[update_var_def, venom_state_component_equality]) >>
  `u.vs_inst_idx - t.vs_inst_idx = n` by decide_tac >>
  `t.vs_inst_idx <= u.vs_inst_idx` by decide_tac >>
  irule fmp_cov_from_endpoint >>
  conj_tac >- (qexists_tac `rpolicy` >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`G`,`PG`,`bb`,`fn`,`inst`,`lo`,`F`,
                `s`,`sm`,`stk`,`tn`,`ts`,`u`] >> simp[] >>
  rpt strip_tac >>
  `i = t.vs_inst_idx /\ 0 < n` by decide_tac >>
  qpat_x_assum `n = 0 \/ _` strip_assume_tac
  >- fs[] >>
  gvs[get_instruction_def, fmp_inserted_op_def, mk_inst_def]
QED

Theorem fmp_cov_control_raw[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  active_inst fn' ti t /\ fmp_cov D C C' vs vs' fmp eom stk' fn' t /\
  MEM ti.inst_opcode [JMP; JNZ; DJMP; INVOKE; RET; RETFMP; DRET] ==>
  ?stk PG G tn fn inst s sm lo ts restored.
    frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    ~s.vs_halted /\ inst.inst_opcode <> SETFMP /\
    fmp_stage_rel_with_marks D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom restored
      stk PG G tn fn s lo t ts /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    fmp_cov_stack C' stk ts stk'
Proof
  rpt strip_tac >>
  qpat_x_assum `fmp_cov _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[fmp_cov_def] >> strip_tac
  >- (Cases_on `t.vs_inst_idx = t1.vs_inst_idx`
      >- (`t1 = t` by
            (qpat_x_assum `!k. fmp_target_run _ _ _ _ _ _` (qspec_then `0` mp_tac) >>
             simp[] >> strip_tac >> drule fmp_target_run_zero >> simp[]) >>
          qpat_x_assum `t1 = t` SUBST_ALL_TAC >>
          qexistsl [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`, `sm`, `lo`, `ts`, `restored`] >>
          asm_rewrite_tac[]) >>
      drule_all fmp_stage_rel_with_marks_imp >> strip_tac >>
      drule_all fmp_cov_target_labels >> strip_tac >>
      drule_all active_inst_block_lookup >> strip_tac >>
      qpat_x_assum `!i. _ <= i /\ _ ==> _` (qspec_then `t.vs_inst_idx` mp_tac) >>
      simp[] >> strip_tac >> gvs[get_instruction_def, fmp_inserted_op_def]) >>
  drule_all active_inst_block_lookup >> strip_tac >>
  gvs[] >>
  Cases_on `t.vs_inst_idx = j` >>
  gvs[revert_forward_pair_def, get_instruction_def] >>
  `ti.inst_opcode = ASSIGN` by
    (first_x_assum irule >> qexists_tac `t.vs_inst_idx` >> simp[get_instruction_def]) >>
  gvs[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  Cases_on `MEM inst.inst_opcode [DALLOCA; RETPC_PARAM]`
  >- (mp_tac (Q.INST
         [`i` |-> `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
            (fmp_stage_root infos ctx fn) lbl bb.bb_instructions idx +
            (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0)`]
         fmp_stage_inserted_at) >>
      impl_tac >- (simp[fmp_cov_tidx_lt] >> rw[] >> fs[]) >>
      strip_tac >> gvs[get_instruction_def, fmp_inserted_op_def]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (qpat_x_assum `inst = _` SUBST_ALL_TAC >>
      drule_all fmp_stage_invoke_inst >> strip_tac >>
      gvs[get_instruction_def]) >>
  `~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by fs[] >>
  drule_all fmp_stage_kept_inst >> strip_tac >>
  gvs[get_instruction_def]
QED
*)
Theorem fmp_stage_control_inst[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\ inst = EL idx bb.bb_instructions /\
  pre_fmp_opcode inst.inst_opcode /\
  lookup_block lbl fn'.fn_blocks = SOME bt /\
  get_instruction bt
    (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx +
     (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0)) = SOME ti /\
  MEM ti.inst_opcode [JMP; JNZ; DJMP; INVOKE; RET; RETFMP; DRET] ==>
  inst.inst_opcode = ti.inst_opcode /\
  (ti.inst_opcode <> INVOKE ==> inst = ti)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `plan = fmp_stage_plan infos ctx fn` >>
  qabbrev_tac `pos = fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl)
                       lbl bb.bb_instructions` >>
  qabbrev_tac `r:num = if (lbl,idx) IN FDOM plan then 1 else 0` >>
  `!b j. lookup_block lbl fn'.fn_blocks = SOME b /\ j = pos idx + r /\
         j < LENGTH b.bb_instructions ==> ti = EL j b.bb_instructions` by
    (rpt strip_tac >> `get_instruction b j = SOME ti` by gvs[] >>
     fs[get_instruction_def]) >>
  pop_assum $ mk_asm "target_fetch" >>
  (* The rewritten cases share the layout suppliers' parameter-count root. *)
  Cases_on `MEM inst.inst_opcode [DALLOCA; RETPC_PARAM] \/ inst.inst_opcode = INVOKE`
  >- (qabbrev_tac `root = if fn_is_context_entry ctx fn /\
                                  IS_SOME (fmp_stage_root infos ctx fn) then
          (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
             NONE => NONE
           | SOME labels => if MEM lbl labels then
               SOME (lbl, if fn_entry_label fn = SOME lbl then
                 LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
                 else phi_prefix_length bb.bb_instructions) else NONE)
        else fmp_stage_root infos ctx fn` >>
      `!j. pos j = fmp_stage_tidx plan root lbl bb.bb_instructions j` by
        (qunabbrev_tac `root` >> qunabbrev_tac `pos` >> gen_tac >>
         Cases_on `fmp_stage_root infos ctx fn`
         >- simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
         rename1 `fmp_stage_root infos ctx fn = SOME rp` >> PairCases_on `rp` >>
         reverse (Cases_on `fn_is_context_entry ctx fn`)
         >- (Cases_on `lbl = rp0` >>
             simp[fmp_stage_root_at_def, fmp_stage_roots_def,
                  alistTheory.ALOOKUP_def, fmp_stage_tidx_def]) >>
         drule_all (Q.INST [`infos` |-> `infos`] fmp_control_source_root) >>
         disch_then (fn th => simp[th]) >>
         qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
         simp[fmp_stage_root_def, AllCaseEqs()] >> rpt strip_tac >>
         qpat_x_assum `case FLOOKUP infos fn.fn_name of NONE => F | SOME info => _` mp_tac >>
         Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >>
         Cases_on `FLOOKUP infos fn.fn_name` >> simp[]) >>
      Cases_on `inst.inst_opcode = INVOKE`
      >- (`(EL idx bb.bb_instructions).inst_opcode = INVOKE` by metis_tac[] >>
          drule_all fmp_stage_invoke_inst >> strip_tac >>
          qunabbrev_tac `root` >> qunabbrev_tac `r` >> qunabbrev_tac `plan` >>
          qpat_assum `!j. pos j = _` (fn th => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [GSYM th])) >>
          `ti = EL (pos idx + (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0))
                    bb'.bb_instructions` by
            (asm "target_fetch" irule >> rpt conj_tac >> (REFL_TAC ORELSE FIRST_ASSUM ACCEPT_TAC)) >>
          qpat_x_assum `ti = _` SUBST1_TAC >> simp[]) >>
      `MEM (EL idx bb.bb_instructions).inst_opcode [DALLOCA; RETPC_PARAM]` by
        (qpat_assum `inst = _` (SUBST1_TAC o SYM) >> fs[]) >>
      `pos idx + r < pos (SUC idx)` by
        (qunabbrev_tac `pos` >> qunabbrev_tac `r` >>
         irule (cj 1 fmp_cov_tidx_lt) >> fs[MEM]) >>
      `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
           pos idx + r < LENGTH b.bb_instructions /\
           fmp_inserted_op (EL (pos idx + r) b.bb_instructions).inst_opcode` by
        (irule fmpStageCoverMemAssembleTheory.fmp_cover_inserted_from_root_structural >>
         conj_tac >- simp[fmp_inserted_op_def] >>
         qexistsl_tac [`bb`, `ctx`, `fn`, `idx`, `infos`, `runner`] >>
         qunabbrev_tac `root` >> qunabbrev_tac `r` >> qunabbrev_tac `plan` >>
         qpat_x_assum `!j. pos j = _` (pure_rewrite_tac o single o GSYM) >>
         Cases_on `idx = 0` >> simp[]) >>
      `ti = EL (pos idx + r) b.bb_instructions` by
        (asm "target_fetch" irule >> simp[]) >>
      `fmp_inserted_op ti.inst_opcode` by
        (qpat_assum `ti = _` SUBST1_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
      qpat_x_assum `MEM ti.inst_opcode _` mp_tac >>
      qpat_x_assum `fmp_inserted_op ti.inst_opcode` mp_tac >>
      simp[NoAsms, fmp_inserted_op_def, DISJ_IMP_THM]) >>
  `~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by
    (qpat_assum `~(MEM inst.inst_opcode _ \/ _)` mp_tac >> simp[NoAsms]) >>
  `bb_well_formed bb` by
    (`o1_fn_shape C fn` by fs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM] >>
     fs[o1_fn_shape_def, wf_function_def] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
  `?b j. lookup_block lbl fn'.fn_blocks = SOME b /\ j = pos idx + r /\
          j < LENGTH b.bb_instructions /\ EL j b.bb_instructions = inst` by
    (qunabbrev_tac `r` >> qunabbrev_tac `pos` >> qunabbrev_tac `plan` >>
     qpat_assum `inst = _` SUBST1_TAC >>
     irule fmpStageOpCodeTheory.fmp_stage_kept_inst_at >>
     qpat_assum `inst = EL idx bb.bb_instructions`
       (fn th => pure_rewrite_tac[GSYM th]) >>
     fs[MEM] >> qexists_tac `runner` >> first_assum ACCEPT_TAC) >>
  `ti = EL j b.bb_instructions` by (asm "target_fetch" irule >> simp[]) >>
  metis_tac[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all fmp_cov_control_raw >> strip_tac >>
  `ti.inst_opcode <> ASSIGN` by fs[] >>
  drule_all fmp_cov_control_restore >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[o1_fn_shape_def, wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[active_inst_block_lookup] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ restored _ _ _ _ _ _ _ _ _` kall_tac >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
  `pre_fmp_opcode inst.inst_opcode` by fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
  `inst.inst_opcode = ti.inst_opcode /\
   (ti.inst_opcode <> INVOKE ==> inst = ti)` by
    (mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `idx` |-> `s.vs_inst_idx`]
       fmp_stage_control_inst) >>
     impl_tac >- fs[get_instruction_def] >> simp[]) >>
  qexistsl [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`, `sm'`, `lo'`, `ts`] >>
  asm_rewrite_tac[]
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 2003625 proof
Proof
  strip_tac >> drule_all fmp_cov_control_raw >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[o1_fn_shape_def, wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[active_inst_block_lookup] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   inst = EL s.vs_inst_idx bb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom T
     stk PG G tn fn s lo t ts` by
    (Cases_on `restored` >- FIRST_ASSUM ACCEPT_TAC >>
     qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ F _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
     FULL_SIMP_TAC bool_ss [optionTheory.SOME_11] >>
     qpat_x_assum `_ = (fn':ir_function)` SUBST_ALL_TAC >>
     qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ F _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE bool_ss [fmp_frame_rel_def, LET_THM]) >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
       (fn th => RULE_ASSUM_TAC (SIMP_RULE bool_ss [th, optionTheory.option_case_def,
           arithmeticTheory.ADD_0]) >> assume_tac th) >>
     qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
     qabbrev_tac `plan = fmp_stage_plan infos ctx fn` >>
     qabbrev_tac `pos = fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl)
                          lbl bb.bb_instructions` >>
     (* A pending restore would make the current target fetch an inserted op. *)
     `~((lbl,idx) IN FDOM plan)` by
       (strip_tac >>
        qabbrev_tac `root = if fn_is_context_entry ctx fn then
          case (fmp_stage_root infos ctx fn, fmp_entry_root_blocks infos fn) of
            (SOME (entry,p), SOME labels) => if MEM lbl labels then
              SOME (lbl, if lbl = entry then p else phi_prefix_length bb.bb_instructions)
              else NONE
          | _ => NONE
         else fmp_stage_root infos ctx fn` >>
        `!j. pos j = fmp_stage_tidx plan root lbl bb.bb_instructions j` by
          (`!ls key (p:string -> num). alist$ALOOKUP (MAP (\l. (l,p l)) ls) key =
                      if MEM key ls then SOME (p key) else NONE` by
             (Induct >> simp[alistTheory.ALOOKUP_def] >> metis_tac[]) >>
           qpat_x_assum `lbl = t.vs_current_bb` kall_tac >>
           qunabbrev_tac `root` >> qunabbrev_tac `pos` >> gen_tac >>
           Cases_on `fmp_stage_root infos ctx fn`
           >- simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
           rename1 `fmp_stage_root infos ctx fn = SOME rp` >> PairCases_on `rp` >>
           reverse (Cases_on `fn_is_context_entry ctx fn`)
           >- (Cases_on `lbl = rp0` >>
               simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def,
                    fmp_stage_tidx_def]) >>
           Cases_on `fmp_entry_root_blocks infos fn`
           >- simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
           rename1 `fmp_entry_root_blocks infos fn = SOME labels` >>
           qpat_x_assum `!ls key p. _`
             (qspecl_then [`labels`, `lbl`, `\l. if l = rp0 then rp1 else
               case lookup_block l fn.fn_blocks of
                 SOME b => phi_prefix_length b.bb_instructions | NONE => 0`] mp_tac) >>
           Cases_on `MEM lbl labels` >> simp[fmp_stage_root_at_def, fmp_stage_roots_def]) >>
        `t.vs_inst_idx = pos idx` by FIRST_ASSUM ACCEPT_TAC >>
        `t.vs_inst_idx < pos (SUC idx)` by
          (qpat_assum `t.vs_inst_idx = _` SUBST1_TAC >> simp[Abbr `pos`, fmp_cov_tidx_lt]) >>
        `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
             t.vs_inst_idx < LENGTH b.bb_instructions /\
             fmp_inserted_op (EL t.vs_inst_idx b.bb_instructions).inst_opcode` by
          (irule fmp_stage_inserted_at >>
           qexistsl_tac [`C`,`C'`,`D`,`bb`,`ctx`,`eom`,`fmp`,`fn`,`idx`,
                         `infos`,`plan`,`root`,`rpolicy`,`runner`,`vs`,`vs'`] >>
           qpat_x_assum `!j. pos j = _` (pure_rewrite_tac o single o GSYM) >>
           Cases_on `idx = 0` >> simp[Abbr `root`, Abbr `plan`]) >>
        `b = bt` by
          (qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt` mp_tac >>
           qpat_assum `lbl = t.vs_current_bb` (SUBST1_TAC o SYM) >>
           asm_simp_tac bool_ss [optionTheory.SOME_11]) >>
        `ti = EL t.vs_inst_idx b.bb_instructions` by
          (qpat_assum `get_instruction bt _ = _` mp_tac >>
           qpat_assum `b = bt` (SUBST1_TAC o SYM) >>
           asm_simp_tac bool_ss [get_instruction_def, optionTheory.SOME_11] >> simp[]) >>
        `fmp_inserted_op ti.inst_opcode` by
          (qpat_assum `ti = _` SUBST1_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
        qpat_x_assum `MEM ti.inst_opcode _` mp_tac >>
        qpat_x_assum `fmp_inserted_op ti.inst_opcode` mp_tac >>
        simp[NoAsms, fmp_inserted_op_def, DISJ_IMP_THM]) >>
     (* No plan entry: the idle constructor changes only the restore flag. *)
     simp[fmp_stage_rel_def] >> reverse conj_tac >- (qexists_tac `floor` >> simp[]) >>
     unabbrev_all_tac >> irule fmpStageFmpStepsRestoreIdleTheory.fmp_restore_idle_frame >>
     asm_simp_tac bool_ss [GSYM fn_labels_def] >>
     conj_tac
     >- (rpt gen_tac >> disch_tac >>
         qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _` drule >>
         simp[]) >>
     qexistsl_tac [`bb`, `ctx`, `infos`, `runner`] >>
     qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (SUBST1_TAC o SYM) >>
     asm_simp_tac bool_ss []) >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ restored _ _ _ _ _ _ _ _ _` kall_tac >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  qpat_assum `!bb. lookup_block _ _ = _ ==> _` (drule_then assume_tac) >>
  `pre_fmp_opcode inst.inst_opcode` by fs[pre_fmp_ops_def, EVERY_MEM] >>
  `inst.inst_opcode = ti.inst_opcode /\ (ti.inst_opcode <> INVOKE ==> inst = ti)` by
    (irule fmp_stage_control_inst >> asm_simp_tac bool_ss [] >>
     qexistsl_tac [`C`,`C'`,`D`,`bb`,`bt`,`ctx`,`eom`,`fmp`,`fn`,`fn'`,
                   `s.vs_inst_idx`,`infos`,`s.vs_current_bb`,`rpolicy`,`runner`,`vs`,`vs'`] >>
     qpat_assum `t.vs_current_bb = _` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
     qpat_assum `t.vs_inst_idx = _`
       (fn th => pure_once_rewrite_tac [GSYM (SIMP_RULE bool_ss [] th)]) >>
     asm_simp_tac bool_ss []) >>
  qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`,`sm`,`lo`,`ts`] >> simp[]
QED
*)
Theorem fmp_cov_control_point:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  active_inst fn' ti t /\ fmp_cov D C C' vs vs' fmp eom stk' fn' t /\
  MEM ti.inst_opcode [JMP; JNZ; DJMP; INVOKE; RET; RETFMP; DRET] ==>
  ?stk PG G tn fn inst s sm lo ts.
    frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    ~s.vs_halted /\
    fmp_stage_rel_with_marks D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom T
      stk PG G tn fn s lo t ts /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    fmp_cov_stack C' stk ts stk' /\
    inst.inst_opcode = ti.inst_opcode /\ pre_fmp_opcode inst.inst_opcode /\
    (ti.inst_opcode <> INVOKE ==> inst = ti)
Proof
  strip_tac >> drule_all fmp_cov_control_raw >> strip_tac >>
  drule_all fmp_stage_rel_with_marks_imp >> strip_tac >>
  `pre_fmp_opcode inst.inst_opcode` by
    (drule_all fmpStageOpCodeTheory.fmp_stage_active_facts >>
     disch_then (mp_tac o CONJUNCT1) >>
     qpat_assum `inst.inst_opcode <> SETFMP` (fn th => simp_tac bool_ss [th])) >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[o1_fn_shape_def, wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[active_inst_block_lookup] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   inst = EL s.vs_inst_idx bb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `fmp_stage_rel_with_marks D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom T
     stk PG G tn fn s lo t ts` by
    (Cases_on `restored` >- FIRST_ASSUM ACCEPT_TAC >>
     qpat_x_assum `fmp_stage_rel_with_marks _ _ _ _ _ _ F _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_with_marks_def]) >>
     FULL_SIMP_TAC bool_ss [optionTheory.SOME_11] >>
     qpat_x_assum `_ = (fn':ir_function)` SUBST_ALL_TAC >>
     qpat_x_assum `fmp_frame_rel_with_marks _ _ _ _ _ _ F _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE bool_ss [fmp_frame_rel_with_marks_def, LET_THM]) >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
       (fn th => RULE_ASSUM_TAC (SIMP_RULE bool_ss [th, optionTheory.option_case_def,
           arithmeticTheory.ADD_0]) >> assume_tac th) >>
     qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
     qabbrev_tac `plan = fmp_stage_plan infos ctx fn` >>
     qabbrev_tac `pos = fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl)
                          lbl bb.bb_instructions` >>
     (* A pending restore would make the current target fetch an inserted op. *)
     `~((lbl,idx) IN FDOM plan)` by
       (strip_tac >>
        qabbrev_tac `root = if fn_is_context_entry ctx fn then
          case (fmp_stage_root infos ctx fn, fmp_entry_root_blocks infos (strip_dalloca_restores fn)) of
            (SOME (entry,p), SOME labels) => if MEM lbl labels then
              SOME (lbl, if lbl = entry then p else phi_prefix_length bb.bb_instructions)
              else NONE
          | _ => NONE
         else fmp_stage_root infos ctx fn` >>
        `!j. pos j = fmp_stage_tidx plan root lbl bb.bb_instructions j` by
          (`!ls key (p:string -> num). alist$ALOOKUP (MAP (\l. (l,p l)) ls) key =
                      if MEM key ls then SOME (p key) else NONE` by
             (Induct >> simp[alistTheory.ALOOKUP_def] >> metis_tac[]) >>
           qpat_x_assum `lbl = t.vs_current_bb` kall_tac >>
           qunabbrev_tac `root` >> qunabbrev_tac `pos` >> gen_tac >>
           Cases_on `fmp_stage_root infos ctx fn`
           >- simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
           rename1 `fmp_stage_root infos ctx fn = SOME rp` >> PairCases_on `rp` >>
           reverse (Cases_on `fn_is_context_entry ctx fn`)
           >- (Cases_on `lbl = rp0` >>
               simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def,
                    fmp_stage_tidx_def]) >>
           Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)`
           >- simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
           rename1 `fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels` >>
           qpat_x_assum `!ls key p. _`
             (qspecl_then [`labels`, `lbl`, `\l. if l = rp0 then rp1 else
               case lookup_block l fn.fn_blocks of
                 SOME b => phi_prefix_length b.bb_instructions | NONE => 0`] mp_tac) >>
           Cases_on `MEM lbl labels` >> simp[fmp_stage_root_at_def, fmp_stage_roots_def]) >>
        `t.vs_inst_idx = pos idx` by FIRST_ASSUM ACCEPT_TAC >>
        `t.vs_inst_idx < pos (SUC idx)` by
          (qpat_assum `t.vs_inst_idx = _` SUBST1_TAC >> simp[Abbr `pos`, fmp_cov_tidx_lt]) >>
        `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
             t.vs_inst_idx < LENGTH b.bb_instructions /\
             fmp_inserted_op (EL t.vs_inst_idx b.bb_instructions).inst_opcode` by
          (irule fmp_stage_inserted_at >>
           qexistsl_tac [`C`,`C'`,`D`,`bb`,`ctx`,`eom`,`fmp`,`fn`,`idx`,
                         `infos`,`plan`,`root`,`rpolicy`,`runner`,`vs`,`vs'`] >>
           qpat_x_assum `!j. pos j = _` (pure_rewrite_tac o single o GSYM) >>
           Cases_on `idx = 0` >> simp[Abbr `root`, Abbr `plan`]) >>
        `b = bt` by
          (qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt` mp_tac >>
           qpat_assum `lbl = t.vs_current_bb` (SUBST1_TAC o SYM) >>
           asm_simp_tac bool_ss [optionTheory.SOME_11]) >>
        `ti = EL t.vs_inst_idx b.bb_instructions` by
          (qpat_assum `get_instruction bt _ = _` mp_tac >>
           qpat_assum `b = bt` (SUBST1_TAC o SYM) >>
           asm_simp_tac bool_ss [get_instruction_def, optionTheory.SOME_11] >> simp[]) >>
        `fmp_inserted_op ti.inst_opcode` by
          (qpat_assum `ti = _` SUBST1_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
        qpat_x_assum `MEM ti.inst_opcode _` mp_tac >>
        qpat_x_assum `fmp_inserted_op ti.inst_opcode` mp_tac >>
        simp[NoAsms, fmp_inserted_op_def, DISJ_IMP_THM]) >>
     `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
       (fs[Abbr `lbl`] >>
        metis_tac[venomExecProofsTheory.lookup_block_MEM,
                  venomExecProofsTheory.lookup_block_label]) >>
     simp[fmp_stage_rel_with_marks_def] >>
     reverse conj_tac >- (qexists_tac `floor` >> simp[]) >>
     simp[fmp_frame_rel_with_marks_def, LET_THM] >>
     qexistsl_tac [`infos`, `ctx`, `runner`] >>
     qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb` (mk_asm "source_block") >>
     qunabbrev_tac `pos` >> qunabbrev_tac `plan` >>
     qunabbrev_tac `lbl` >> qunabbrev_tac `idx` >>
     qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
     asm "source_block" (fn th => PURE_REWRITE_TAC [th, optionTheory.option_case_def]) >>
     qpat_x_assum `MEM ti.inst_opcode _` kall_tac >>
     Cases_on `fmp_stage_roots infos ctx fn` >> fs[]
     >- (rpt strip_tac >> res_tac >> fs[]) >>
     conj_tac >- (rpt strip_tac >> res_tac >> fs[]) >>
     `SND (fmp_pop_at infos (strip_dalloca_restores fn)
        (liveness_analyze (strip_dalloca_restores fn)) env
        (s.vs_current_bb,fmp_erased_index bb.bb_instructions s.vs_inst_idx)
        (EL s.vs_inst_idx bb.bb_instructions) st) = st.frs_stack` by
       (qpat_assum `bb.bb_label = s.vs_current_bb` (fn th => pure_rewrite_tac[GSYM th]) >>
        irule fmpStageFmpStepsRestoreIdleTheory.fmp_restore_idle_pop >>
        simp[GSYM fn_labels_def] >> metis_tac[]) >>
     simp[]) >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ restored _ _ _ _ _ _ _ _ _` kall_tac >>
  qpat_assum `fmp_stage_rel_with_marks _ _ _ _ _ _ T _ _ _ _ _ _ _ _ _`
    (assume_tac o MATCH_MP fmp_stage_rel_with_marks_imp) >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  qpat_assum `!bb. lookup_block _ _ = _ ==> _` (drule_then assume_tac) >>
  `inst.inst_opcode = ti.inst_opcode /\ (ti.inst_opcode <> INVOKE ==> inst = ti)` by
    (irule fmp_stage_control_inst >> asm_simp_tac bool_ss [] >>
     qexistsl_tac [`C`,`C'`,`D`,`bb`,`bt`,`ctx`,`eom`,`fmp`,`fn`,`fn'`,
                   `s.vs_inst_idx`,`infos`,`s.vs_current_bb`,`rpolicy`,`runner`,`vs`,`vs'`] >>
     qpat_assum `t.vs_current_bb = _` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
     qpat_assum `t.vs_inst_idx = _`
       (fn th => pure_once_rewrite_tac [GSYM (SIMP_RULE bool_ss [] th)]) >>
     asm_simp_tac bool_ss []) >>
  qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`,`sm`,`lo`,`ts`] >> simp[]
QED
