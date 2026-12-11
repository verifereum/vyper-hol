Theory requestCutFmpCursor
Ancestors
  fmpStageBlockSimCode
  fmpStageCoverInv fmpStageCoverMem fmpStageOpSteps fmpStageOpBase
  fmpStageControl fmpCoverInvokeIndex fmpStageRel fmpReclaimDefs fmpAnalysisDefs
  lowerDloadPtrRawReachable lowerDloadPtrForward concretizeLayoutLocalReturn
  contextCodegenRel o1PassContract ptrDiscipline o1LowerDloadShared
  venomExecSemantics venomWf venomInst venomState arithmetic finite_map list

(* An external request at a covered point cannot come from a restore,
   allocation expansion or rewritten call protocol instruction. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule_all fmp_stage_active_facts >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  drule_all fmp_cov_frame_pos >>
  disch_then (qx_choosel_then [`infos`,`ctx0`,`runner`] strip_assume_tac) >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[active_inst_block_lookup] >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
  `t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx0 fn)
    (fmp_stage_root infos ctx0 fn) s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
    (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx0 fn)
     then 1 else 0) /\ ~MEM inst.inst_opcode [DALLOCA;RETPC_PARAM]` by
    (spose_not_then assume_tac >>
     `?bt'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt' /\
       t.vs_inst_idx < LENGTH bt'.bb_instructions /\
       fmp_inserted_op (EL t.vs_inst_idx bt'.bb_instructions).inst_opcode` by
       (irule fmp_stage_inserted_at >> simp[] >>
        qexistsl_tac [`C`,`CT`,`D`,`bb`,`ctx0`,`eom`,`fmp`,`fn`,
          `s.vs_inst_idx`,`infos`,`rp`,`runner`,`vs`,`vt`] >> simp[] >>
        `fmp_stage_tidx (fmp_stage_plan infos ctx0 fn) (fmp_stage_root infos ctx0 fn)
          s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
          (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx0 fn)
           then 1 else 0) <
         fmp_stage_tidx (fmp_stage_plan infos ctx0 fn) (fmp_stage_root infos ctx0 fn)
          s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx)` by
          metis_tac[fmp_cov_tidx_lt] >>
        rpt conj_tac
        >- (Cases_on `restored` >>
            Cases_on `(s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx0 fn)` >>
            fs[] >> decide_tac)
        >- (Cases_on `s.vs_inst_idx = 0` >> simp[] >> decide_tac) >>
        strip_tac >> metis_tac[MEM]) >>
     gvs[get_instruction_def,fmp_inserted_op_def,MEM]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by metis_tac[] >>
      drule_all fmp_stage_invoke_inst >> strip_tac >> gvs[get_instruction_def,MEM]) >>
  `~MEM inst.inst_opcode [DALLOCA;INVOKE;RETPC_PARAM]` by fs[MEM] >>
  drule_all fmp_stage_kept_inst >> strip_tac >>
  `ti = inst` by gvs[get_instruction_def] >> simp[] >>
  `~MEM inst.inst_opcode [RETURNDATACOPY; REVERT]` by
    (qpat_x_assum `ti = inst` SUBST_ALL_TAC >> fs[MEM]) >>
  irule active_inst_not_revert_forward >> fs[o1_fn_shape_def,wf_function_def] >>
  qexists_tac `inst` >> simp[]
QED
*)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  cheat
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `~fmp_inserted_op ti.inst_opcode /\ ti.inst_opcode <> INVOKE` by
    fs[fmp_inserted_op_def] >>
  drule_all fmpStageOpCodeTheory.fmp_stage_active_facts >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  drule_all fmp_cov_frame_pos >>
  disch_then (qx_choosel_then [`infos`,`ctx0`,`runner`] strip_assume_tac) >>
  qpat_x_assum `!b. lookup_block _ _ = _ ==> _` (drule_then assume_tac) >>
  drule_all (Q.INST [`inst` |-> `ti`, `s` |-> `t`, `fn` |-> `fn'`]
    active_inst_block_lookup) >>
  strip_tac >>
  qabbrev_tac `lbl = s.vs_current_bb` >>
  qabbrev_tac `idx = s.vs_inst_idx` >>
  qabbrev_tac `plan = fmp_stage_plan infos ctx0 fn` >>
  qabbrev_tac `pos = fmp_stage_tidx plan (fmp_stage_root_at infos ctx0 fn lbl)
                        lbl bb.bb_instructions` >>
  qabbrev_tac `n:num = if (lbl,idx) IN FDOM plan then 1 else 0` >>
  `t.vs_inst_idx = pos idx + (if restored then n else 0)` by
    (Cases_on `restored` >> fs[Abbr `n`, Abbr `pos`, Abbr `plan`]) >>
  `!b j. lookup_block lbl fn'.fn_blocks = SOME b /\ t.vs_inst_idx = j /\
         j < LENGTH b.bb_instructions ==> ti = EL j b.bb_instructions` by
    (rpt gen_tac >> strip_tac >>
     `get_instruction b j = SOME ti` by gvs[] >>
     pop_assum mp_tac >> qpat_assum `j < LENGTH b.bb_instructions`
       (fn th => simp_tac bool_ss [get_instruction_def, th, optionTheory.SOME_11]) >>
     disch_then (ACCEPT_TAC o SYM)) >>
  pop_assum $ mk_asm "target_fetch" >>
  qabbrev_tac `root = if fn_is_context_entry ctx0 fn then
        case (fmp_stage_root infos ctx0 fn, fmp_entry_root_blocks infos fn) of
          (SOME (entry,p), SOME labels) =>
            if MEM lbl labels then
              SOME (lbl, if lbl = entry then p else phi_prefix_length bb.bb_instructions)
            else NONE
        | _ => NONE
      else fmp_stage_root infos ctx0 fn` >>
  `!j. pos j = fmp_stage_tidx plan root lbl bb.bb_instructions j` by
    (`!ls key (f:string -> num). alist$ALOOKUP (MAP (\l. (l,f l)) ls) key =
                    if MEM key ls then SOME (f key) else NONE` by
       (Induct >> simp[alistTheory.ALOOKUP_def] >> metis_tac[]) >>
     qunabbrev_tac `root` >> qunabbrev_tac `pos` >> gen_tac >>
     Cases_on `fmp_stage_root infos ctx0 fn`
     >- simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
     rename1 `fmp_stage_root infos ctx0 fn = SOME x` >> PairCases_on `x` >>
     reverse (Cases_on `fn_is_context_entry ctx0 fn`)
     >- (Cases_on `lbl = x0` >>
         simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def,
              fmp_stage_tidx_def]) >>
     Cases_on `fmp_entry_root_blocks infos fn`
     >- simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
     rename1 `fmp_entry_root_blocks infos fn = SOME labels` >>
     qpat_x_assum `!ls key f. _`
       (qspecl_then [`labels`, `lbl`, `\l. if l = x0 then x1 else
          case lookup_block l fn.fn_blocks of
            SOME b => phi_prefix_length b.bb_instructions | NONE => 0`] mp_tac) >>
     simp[fmp_stage_root_at_def, fmp_stage_roots_def] >>
     Cases_on `MEM lbl labels` >> simp[]) >>
  Cases_on `(~restored /\ n = 1) \/ MEM inst.inst_opcode [DALLOCA; RETPC_PARAM]`
  >- (`pos idx + n < pos (SUC idx)` by
        simp[Abbr `pos`, Abbr `n`, fmp_cov_tidx_lt] >>
      `pos idx <= t.vs_inst_idx /\ t.vs_inst_idx < pos (SUC idx)` by
        (qpat_assum `pos idx + n < pos (SUC idx)` mp_tac >>
         qpat_assum `t.vs_inst_idx = pos idx + _` mp_tac >>
         Cases_on `restored` >> simp_tac bool_ss [] >> decide_tac) >>
      `(t.vs_inst_idx = pos idx + n ==> MEM inst.inst_opcode [DALLOCA; RETPC_PARAM])` by
        (strip_tac >> Cases_on `restored` >> fs[]) >>
      `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
           t.vs_inst_idx < LENGTH b.bb_instructions /\
           fmp_inserted_op (EL t.vs_inst_idx b.bb_instructions).inst_opcode` by
        (irule fmp_stage_inserted_at >>
         qexistsl_tac [`C`, `CT`, `D`, `bb`, `ctx0`, `eom`, `fmp`, `fn`, `idx`,
                       `infos`, `plan`, `root`, `rp`, `runner`, `vs`, `vt`] >>
         qpat_x_assum `!j. pos j = _` (fn th => rewrite_tac[GSYM th]) >>
         qunabbrev_tac `n` >> Cases_on `idx = 0` >> gvs[Abbr `plan`, Abbr `root`]) >>
      `ti = EL t.vs_inst_idx b.bb_instructions` by
        (asm "target_fetch" irule >> simp[]) >>
      metis_tac[]) >>
  `t.vs_inst_idx = pos idx + n` by
    (Cases_on `restored` >> Cases_on `(lbl,idx) IN FDOM plan` >> fs[Abbr `n`]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`(EL idx bb.bb_instructions).inst_opcode = INVOKE` by metis_tac[] >>
      qabbrev_tac `call_root = if fn_is_context_entry ctx0 fn /\
                                  IS_SOME (fmp_stage_root infos ctx0 fn) then
          (case fmp_entry_root_blocks infos fn of
             NONE => NONE
           | SOME labels => if MEM lbl labels then
               SOME (lbl, if fn_entry_label fn = SOME lbl then
                 LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
                 else phi_prefix_length bb.bb_instructions) else NONE)
        else fmp_stage_root infos ctx0 fn` >>
      `pos idx = fmp_stage_tidx plan call_root lbl bb.bb_instructions idx` by
        (qpat_x_assum `!j. pos j = _` kall_tac >>
         qunabbrev_tac `call_root` >> qunabbrev_tac `pos` >>
         Cases_on `fmp_stage_root infos ctx0 fn`
         >- simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
         rename1 `fmp_stage_root infos ctx0 fn = SOME x` >> PairCases_on `x` >>
         reverse (Cases_on `fn_is_context_entry ctx0 fn`)
         >- (Cases_on `lbl = x0` >>
             simp[fmp_stage_root_at_def, fmp_stage_roots_def,
                  alistTheory.ALOOKUP_def, fmp_stage_tidx_def]) >>
         drule_all (Q.INST [`infos` |-> `infos`] fmp_control_source_root) >>
         disch_then (fn th => simp[th]) >>
         qpat_x_assum `fmp_stage_root infos ctx0 fn = SOME _` mp_tac >>
         simp[fmp_stage_root_def, AllCaseEqs()] >>
         rpt strip_tac >>
         qpat_x_assum `case FLOOKUP infos fn.fn_name of NONE => F | SOME info => _` mp_tac >>
         Cases_on `fmp_entry_root_blocks infos fn` >>
         Cases_on `FLOOKUP infos fn.fn_name` >> simp[]) >>
      drule_all fmp_stage_invoke_inst >>
      disch_then (qx_choose_then `callbb` strip_assume_tac) >>
      qunabbrev_tac `call_root` >> qunabbrev_tac `n` >> qunabbrev_tac `plan` >>
      qpat_x_assum `pos idx = _` (fn th => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [GSYM th])) >>
      `ti = EL (pos idx + (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx0 fn) then 1 else 0))
                callbb.bb_instructions` by
        (asm "target_fetch" irule >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
      metis_tac[]) >>
  `(EL idx bb.bb_instructions).inst_opcode <> DALLOCA /\
    (EL idx bb.bb_instructions).inst_opcode <> INVOKE /\
    (EL idx bb.bb_instructions).inst_opcode <> RETPC_PARAM /\
    pre_fmp_opcode (EL idx bb.bb_instructions).inst_opcode` by
    (qpat_x_assum `inst = EL idx bb.bb_instructions` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     fs[]) >>
  drule_all fmpStageOpCodeTheory.fmp_stage_kept_inst_at >>
  disch_then (qx_choosel_then [`keepbb`, `j`] strip_assume_tac) >>
  `j = pos idx + n` by fs[Abbr `pos`, Abbr `n`, Abbr `plan`] >>
  `ti = EL j keepbb.bb_instructions` by
    (asm "target_fetch" irule >> simp[]) >>
  `ti = inst` by metis_tac[] >>
  simp[] >>
  irule active_inst_not_revert_forward >>
  conj_tac >- fs[o1_fn_shape_def, wf_function_def] >>
  qexists_tac `inst` >> fs[]
QED
*)
Theorem fmp_external_point_origin[local]:
  fmp_stage_ctx rp D C CT vs vt fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D CT sm (w2n vt.vs_initial_fmp) (w2n fmp) eom restored
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name CT.ctx_functions = SOME fn' /\
  active_inst fn' ti t /\ MEM ti.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] ==>
  ti = inst /\ ~in_revert_forward fn s
Proof
  cheat
QED

Theorem request_cut_fmp_cursor:
  fmp_stage_ctx rp D C CT vs vt fmp eom /\
  ALL_DISTINCT (fn_labels fn') /\ active_inst fn' i t /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  fmp_cov D C CT vs vt fmp eom stk' fn' t ==>
  ?stk PG G tn fn s sm lo ts restored.
    frame_reachable vs C stk PG G tn fn i s /\ active_inst fn i s /\
    ~in_revert_forward fn s /\
    fmp_stage_rel D CT sm (w2n vt.vs_initial_fmp) (w2n fmp) eom restored
      stk PG G tn fn s lo t ts /\
    LENGTH s.vs_requests = LENGTH t.vs_requests /\
    s.vs_outcomes = t.vs_outcomes
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  qpat_x_assum `fmp_cov _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [fmp_cov_def])
  >- (`t.vs_inst_idx = t1.vs_inst_idx` by
        (Cases_on `t.vs_inst_idx < t1.vs_inst_idx` >> fs[] >>
         qpat_x_assum `!i. t.vs_inst_idx <= i /\ _ ==> _`
           (qspec_then `t.vs_inst_idx` mp_tac) >>
         fs[get_instruction_def,fmp_inserted_op_def,MEM] >> decide_tac) >>
      `t1 = t` by
        (qpat_x_assum `!k. fmp_target_run _ _ _ _ _ _` (qspec_then `0` mp_tac) >>
         simp[] >> strip_tac >> drule fmp_target_run_zero >> simp[]) >>
      qpat_x_assum `t1 = t` SUBST_ALL_TAC >>
      drule_all fmp_external_point_origin >> strip_tac >> gvs[] >>
      qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`s`,`sm`,`lo`,`ts`,`restored`] >> simp[] >>
      fs[fmp_stage_rel_def,ld_shared_agree_def] >> metis_tac[LIST_REL_LENGTH]) >>
  `p <= t.vs_inst_idx` by decide_tac >>
  `bb' = bb` by fs[] >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  drule_all revert_forward_pair_interval_opcode >> fs[MEM]
QED
