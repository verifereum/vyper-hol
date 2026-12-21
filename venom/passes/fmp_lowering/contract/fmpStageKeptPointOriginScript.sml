Theory fmpStageKeptPointOrigin
Ancestors
  fmpStageCoverMem fmpStageControl fmpStageOpBase
  fmpStageOpCode fmpStageFmpStepsInvokePosition fmpStageRel
  lowerDloadPtrRawReachable o1PassContract contextCodegenRel
  fmpStepLayout fmpLowerDefs fmpRestoreEraseShape fmpRestoreErase
  venomExecProps venomWf venomInst venomState finite_map words list

Theorem fmp_cov_kept_point_origin:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  inst.inst_opcode <> SETFMP /\
  fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom restored
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' ti t /\ ~fmp_inserted_op ti.inst_opcode /\
  ti.inst_opcode <> INVOKE ==>
  ti = inst
Proof
  strip_tac >>
  drule_all fmp_stage_active_facts >> simp[] >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `bb_well_formed bb` by
    (drule lookup_block_MEM >> fs[o1_fn_shape_def, wf_function_def, EVERY_MEM]) >>
  `?infos ctx runner.
    fmp_stage_lowered infos ctx runner fn fn' /\
    t.vs_current_bb = s.vs_current_bb /\
    t.vs_inst_idx =
      fmp_stage_tidx (fmp_stage_plan infos ctx fn)
        (fmp_stage_root_at infos ctx fn s.vs_current_bb)
        s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
      (if restored /\ (s.vs_current_bb,s.vs_inst_idx) IN
                       FDOM (fmp_stage_plan infos ctx fn) then 1 else 0)` by
    (qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[NoAsms, fmp_stage_rel_def, fmp_frame_rel_def, LET_THM] >>
     strip_tac >> gvs[] >> qexistsl_tac [`infos`, `ctx`, `runner`] >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn')` by
    (qpat_assum `fmp_stage_lowered _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE bool_ss [fmp_stage_lowered_def, LET_THM]) >>
     `fmp_lower_function (strip_ctx_dalloca_restores ctx) sp
         (strip_dalloca_restores fn) = SOME (fn',sp')` by
       simp[fmp_lower_function_def] >>
     drule fmp_lower_function_preserves_labels >>
     fs[o1_fn_shape_def, wf_function_def]) >>
  drule_all (Q.INST [`inst` |-> `ti`, `s` |-> `t`, `fn` |-> `fn'`]
    active_inst_block_lookup) >> strip_tac >>
  qabbrev_tac `lbl = s.vs_current_bb` >>
  qabbrev_tac `idx = s.vs_inst_idx` >>
  qabbrev_tac `plan = fmp_stage_plan infos ctx fn` >>
  qabbrev_tac `pos = fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl)
                       lbl bb.bb_instructions` >>
  qabbrev_tac `n:num = if (lbl,idx) IN FDOM plan then 1 else 0` >>
  `t.vs_inst_idx = pos idx + (if restored then n else 0)` by
    (Cases_on `restored` >> fs[Abbr `n`]) >>
  `!b j. lookup_block lbl fn'.fn_blocks = SOME b /\ t.vs_inst_idx = j /\
         j < LENGTH b.bb_instructions ==> ti = EL j b.bb_instructions` by
    (rpt strip_tac >>
     `get_instruction b j = SOME ti` by gvs[] >>
     pop_assum mp_tac >> simp[get_instruction_def]) >>
  Cases_on `(~restored /\ n = 1) \/ MEM inst.inst_opcode [DALLOCA; RETPC_PARAM]`
  >- (qabbrev_tac `root = if fn_is_context_entry ctx fn then
        case (fmp_stage_root infos ctx fn, fmp_entry_root_blocks infos (strip_dalloca_restores fn)) of
          (SOME (entry,p), SOME labels) =>
            if MEM lbl labels then
              SOME (lbl, if lbl = entry then p else phi_prefix_length bb.bb_instructions)
            else NONE
        | _ => NONE
      else fmp_stage_root infos ctx fn` >>
      `!j. pos j = fmp_stage_tidx plan root lbl bb.bb_instructions j` by
        (`!ls key (f:string -> num). alist$ALOOKUP (MAP (\l. (l,f l)) ls) key =
                  if MEM key ls then SOME (f key) else NONE` by
           (Induct >> simp[alistTheory.ALOOKUP_def] >> metis_tac[]) >>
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
         qpat_x_assum `!ls key f. _`
           (qspecl_then [`labels`, `lbl`, `\l. if l = rp0 then rp1 else
              case lookup_block l fn.fn_blocks of
                SOME b => phi_prefix_length b.bb_instructions | NONE => 0`] mp_tac) >>
         simp[fmp_stage_root_at_def, fmp_stage_roots_def] >>
         Cases_on `MEM lbl labels` >> simp[]) >>
      `(EL idx bb.bb_instructions).inst_opcode <> SETFMP` by metis_tac[] >>
      `pos idx + n < pos (SUC idx)` by
        (qpat_assum `!j. pos j = _` (fn th => pure_rewrite_tac[th]) >>
         Cases_on `root`
         >- (simp[Abbr `n`, fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
             rpt COND_CASES_TAC >> simp[]) >>
         rename1 `fmp_stage_tidx plan (SOME (rp:string # num)) lbl _ idx + n < _` >>
         PairCases_on `rp` >>
         simp[Abbr `n`, fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
         rpt COND_CASES_TAC >> gvs[] >> decide_tac) >>
      `pos idx <= t.vs_inst_idx /\ t.vs_inst_idx < pos (SUC idx)` by
        (qpat_assum `t.vs_inst_idx = pos idx + (if restored then n else 0)`
           (fn th => pure_rewrite_tac[th]) >>
         qpat_assum `pos idx + n < pos (SUC idx)` mp_tac >>
         Cases_on `restored` >> simp_tac bool_ss [] >> decide_tac) >>
      `t.vs_inst_idx = pos idx + n ==> MEM inst.inst_opcode [DALLOCA; RETPC_PARAM]` by
        (strip_tac >> Cases_on `restored` >> fs[]) >>
      `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
           t.vs_inst_idx < LENGTH b.bb_instructions /\
           fmp_inserted_op (EL t.vs_inst_idx b.bb_instructions).inst_opcode` by
        (irule fmp_stage_inserted_at >>
         qexistsl_tac [`C`, `C'`, `D`, `bb`, `ctx`, `eom`, `fmp`, `fn`, `idx`,
                       `infos`, `plan`, `root`, `rpolicy`, `runner`, `vs`, `vs'`] >>
         qpat_x_assum `!j. pos j = _` (fn th => rewrite_tac[GSYM th]) >>
         qunabbrev_tac `n` >> Cases_on `idx = 0` >> gvs[Abbr `plan`, Abbr `root`]) >>
      `ti = EL t.vs_inst_idx b.bb_instructions` by
        (qpat_assum `!b j. lookup_block lbl _ = SOME b /\ _ ==> _` irule >> simp[]) >>
      gvs[]) >>
  `t.vs_inst_idx = pos idx + n` by
    (Cases_on `restored` >> Cases_on `(lbl,idx) IN FDOM plan` >> fs[Abbr `n`]) >>
  `pre_fmp_opcode inst.inst_opcode` by gvs[] >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`(EL idx bb.bb_instructions).inst_opcode = INVOKE` by metis_tac[] >>
      drule_all fmp_stage_invoke_at >>
      disch_then (qx_choosel_then [`invbb`, `j`] (map_every assume_tac o CONJUNCTS)) >>
      `j = pos idx + n` by fs[Abbr `pos`, Abbr `plan`, Abbr `n`] >>
      `ti = EL j invbb.bb_instructions` by
        (qpat_assum `!b j. lookup_block lbl _ = SOME b /\ _ ==> _` irule >> simp[]) >>
      qpat_x_assum `fmp_stage_root _ _ _ = NONE /\ _ \/ _` strip_assume_tac
      >- gvs[] >>
      drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[]) >>
  `(EL idx bb.bb_instructions).inst_opcode <> DALLOCA /\
   (EL idx bb.bb_instructions).inst_opcode <> INVOKE /\
   (EL idx bb.bb_instructions).inst_opcode <> RETPC_PARAM /\
   pre_fmp_opcode (EL idx bb.bb_instructions).inst_opcode` by
    (qpat_assum `inst = EL idx bb.bb_instructions`
       (fn th => pure_rewrite_tac[GSYM th]) >> fs[]) >>
  drule_all fmp_stage_kept_inst_at >>
  disch_then (qx_choosel_then [`keepbb`, `j`] strip_assume_tac) >>
  `j = pos idx + n` by fs[Abbr `pos`, Abbr `plan`, Abbr `n`] >>
  `ti = EL j keepbb.bb_instructions` by
    (qpat_assum `!b j. lookup_block lbl _ = SOME b /\ _ ==> _` irule >> simp[]) >>
  gvs[]
QED
