(*
 * FmpLowering's coverage invariant (fmp_cov, used by fmpStageCoverage) and
 * the memory fact of every covered target state.
 *
 * TOP-LEVEL:
 *   fmp_cov_stack, fmp_cov - the coverage invariant
 *   fmp_cov_mem            - a covered state's memory fact
 *)
Theory fmpStageCoverInv
Ancestors
  fmpStageCoverMem lowerDloadPtrRawReachable fmpStageOpBase fmpStageControl fmpStageRel fmpStepLayout
  o1PassContract ptrDiscipline contextCodegenRel codegenRel unitMemInv
  fmpReclaimDefs fmpAnalysisDefs fmpLowerDefs analysisSimDefs
  passSimulationDefs venomExecSemantics venomExecProps venomWf venomState
  venomInst finite_map words list rich_list fmpStageControlWalk fmpLowerIndexedProps
  fmpCoverInvokeIndex fmpStageBlockSimCode fmpRestoreEraseShape fmpRestoreErase

(* The target's call stack mirrors the source's: each saved target frame
   is the state ts saved at the matching source call, active in the
   lowered caller. *)
Definition fmp_cov_stack_def:
  (fmp_cov_stack C' [] [] [] <=> T) /\
  (fmp_cov_stack C' (f::stk) ((tc,lc)::ts) (g::stk') <=>
     g.cf_state = tc /\
     lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME g.cf_fn /\
     active_inst g.cf_fn g.cf_inst tc /\
     fmp_cov_stack C' stk ts stk') /\
  (fmp_cov_stack C' _ _ _ <=> F)
End

(* A target state of the lowered fn' is covered when it runs only
   inserted instructions, in its block, up to a state t1 related to a
   reachable source point, or when it is past the RETURNDATACOPY of a
   revert forwarding of its block.  The relation is past the point's
   restore (restored) only where a step lemma needs it: at a DALLOCA, an
   INVOKE or a terminator. *)
Definition fmp_cov_def:
  fmp_cov D C C' vs vs' fmp eom stk' fn' t <=>
    (?stk PG G tn fn inst s sm lo t1 ts restored bb'.
       frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
       ~s.vs_halted /\
       (restored ==>
          MEM inst.inst_opcode [DALLOCA; INVOKE] \/
          is_terminator inst.inst_opcode) /\
       fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom restored
         stk PG G tn fn s lo t1 ts /\
       lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
       fmp_cov_stack C' stk ts stk' /\
       t.vs_current_bb = t1.vs_current_bb /\
       lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
       t.vs_inst_idx <= t1.vs_inst_idx /\
       (!k. fmp_target_run k C' fn.fn_name t
              (t1.vs_inst_idx - t.vs_inst_idx) t1) /\
       !i. t.vs_inst_idx <= i /\ i < t1.vs_inst_idx ==>
           i < LENGTH bb'.bb_instructions /\
           fmp_inserted_op (EL i bb'.bb_instructions).inst_opcode) \/
    (?bb' p j. ALL_DISTINCT (fn_labels fn') /\
       lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
       revert_forward_pair bb' p j /\ p < t.vs_inst_idx /\ t.vs_inst_idx <= j)
End

Theorem fmp_cov_quiet[local]:
  fmp_inserted_op ti.inst_opcode \/ MEM ti.inst_opcode [INVOKE; PHI] ==>
  lowered_mem_ok eom f C' fn' ti t
Proof
  rw[fmp_inserted_op_def, lowered_mem_ok_def] >>
  simp[inst_mem_ranges_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def]
QED

Theorem fmp_cov_tidx_lt:
  (EL idx insts).inst_opcode <> SETFMP ==>
  fmp_stage_tidx plan root lbl insts idx +
  (if (lbl,idx) IN FDOM plan then 1 else 0) <
  fmp_stage_tidx plan root lbl insts (SUC idx) /\
  fmp_stage_tidx plan root lbl insts idx <
  fmp_stage_tidx plan root lbl insts (SUC idx)
Proof
  rw[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >> BasicProvers.every_case_tac >> fs[]
QED

Theorem fmp_cov_target_distinct[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ ALL_DISTINCT (fn_labels fn) ==>
  ALL_DISTINCT (fn_labels fn')
Proof
  rw[fmp_stage_lowered_def] >>
  `fmp_lower_function (strip_ctx_dalloca_restores ctx) sp
      (strip_dalloca_restores fn) = SOME (fn',sp')` by
    simp[fmp_lower_function_def] >>
  drule fmp_lower_function_preserves_labels >> simp[]
QED

Theorem fmp_cov_frame_pos:
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  ?infos ctx runner.
    fmp_stage_lowered infos ctx runner fn fn' /\
    t.vs_current_bb = s.vs_current_bb /\ w2n t.vs_initial_fmp = fmp0 /\
    !bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
      t.vs_inst_idx =
        fmp_stage_tidx (fmp_stage_plan infos ctx fn)
          (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions
          s.vs_inst_idx +
        (if restored /\
            (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
         then 1 else 0)
Proof
  rw[fmp_stage_rel_def, fmp_frame_rel_def, LET_THM] >> gvs[] >>
  qexistsl [`infos`, `ctx`, `runner`] >> simp[]
QED

(* A state past a revert forwarding's RETURNDATACOPY is at an ASSIGN or at
   its REVERT. *)
Theorem fmp_cov_tail_mem[local]:
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  revert_forward_pair bb' p j /\ p < t.vs_inst_idx /\ t.vs_inst_idx <= j /\
  get_instruction bb' t.vs_inst_idx = SOME ti ==>
  lowered_mem_ok eom f C' fn' ti t
Proof
  rpt strip_tac >>
  Cases_on `t.vs_inst_idx = j`
  >- (simp[lowered_mem_ok_def, in_revert_forward_def, revert_forward_at_def] >>
      metis_tac[]) >>
  irule fmp_cov_quiet >> simp[fmp_inserted_op_def] >>
  fs[revert_forward_pair_def] >>
  `ti.inst_opcode = ASSIGN` by
    (first_x_assum irule >> qexists_tac `t.vs_inst_idx` >> simp[]) >>
  simp[]
QED

Theorem fmp_cov_forward_no_plan[local]:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  (revert_forward_pair bb idx j \/ revert_forward_pair bb j idx) ==>
  ~((lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn))
Proof
  rpt strip_tac >> drule_all fmp_stage_plan_point >>
  gvs[revert_forward_pair_def, get_instruction_def, fmp_is_reclaim_point_def,
      fmp_callee_info_def, fmp_invoke_target_def]
QED

Theorem fmp_cov_target_labels:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  ALL_DISTINCT (fn_labels fn')
Proof
  rpt strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  irule fmp_cov_target_distinct >>
  fs[o1_fn_shape_def, wf_function_def] >> metis_tac[]
QED

(* At a state related to a reachable source point: the restore and the
   expansions are inserted, a revert forwarding maps to one, an INVOKE or
   PHI touches no memory, and a kept instruction is fmp_stage_kept_mem's. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >> Cases_on `restored` >>
  (
    drule_all fmp_cov_target_labels >> strip_tac >>
    drule_all fmp_stage_frame_facts >> strip_tac >>
    drule_all fmp_cov_frame_pos >> strip_tac >>
    `ALL_DISTINCT (fn_labels fn)` by fs[o1_fn_shape_def, wf_function_def] >>
    `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          get_instruction bb s.vs_inst_idx = SOME inst` by
      metis_tac[active_inst_block_lookup] >>
    `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
          get_instruction bt t.vs_inst_idx = SOME ti` by
      metis_tac[active_inst_block_lookup] >>
    qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
    qpat_x_assum `get_instruction bb _ = _` mp_tac >>
    simp[get_instruction_def] >> strip_tac >> gvs[] >>
    Cases_on `((s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn) /\
               t.vs_inst_idx =
                 fmp_stage_tidx (fmp_stage_plan infos ctx fn)
                   (fmp_stage_root infos ctx fn) s.vs_current_bb
                   bb.bb_instructions s.vs_inst_idx) \/
              MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
                [DALLOCA; RETPC_PARAM]`
    >- (mp_tac (Q.INST [`i` |-> `t.vs_inst_idx`, `idx` |-> `s.vs_inst_idx`,
                        `lbl` |-> `s.vs_current_bb`] fmp_stage_inserted_at) >>
        impl_tac
        >- (qspecl_then [`fmp_stage_plan infos ctx fn`,
                         `fmp_stage_root infos ctx fn`, `s.vs_current_bb`,
                         `bb.bb_instructions`, `s.vs_inst_idx`] assume_tac
              (Q.GENL [`plan`, `root`, `lbl`, `insts`, `idx`] fmp_cov_tidx_lt) >>
            rw[] >> gvs[]) >>
        strip_tac >> irule fmp_cov_quiet >> gvs[get_instruction_def]) >>
    Cases_on `in_revert_forward fn s`
    >- (`?p j. revert_forward_pair bb p j /\
               (s.vs_inst_idx = p \/ s.vs_inst_idx = j)` by
          (gvs[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
        `~((s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
          metis_tac[fmp_cov_forward_no_plan] >>
        drule_all fmp_stage_forward_lift >> strip_tac >>
        simp[lowered_mem_ok_def, in_revert_forward_def, revert_forward_at_def] >>
        gvs[] >> metis_tac[]) >>
    Cases_on `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE`
    >- (drule_all fmp_stage_invoke_inst >> strip_tac >>
        irule fmp_cov_quiet >> gvs[get_instruction_def]) >>
    `pre_fmp_opcode (EL s.vs_inst_idx bb.bb_instructions).inst_opcode` by
      fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
    mp_tac (Q.INST [`inst` |-> `EL s.vs_inst_idx bb.bb_instructions`,
                    `idx` |-> `s.vs_inst_idx`, `lbl` |-> `s.vs_current_bb`]
              fmp_stage_kept_inst) >>
    impl_tac >- gvs[] >>
    strip_tac >> gvs[get_instruction_def] >>
    Cases_on `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = PHI`
    >- (irule fmp_cov_quiet >> gvs[]) >>
    simp[lowered_mem_ok_def] >> disj2_tac >>
    mp_tac (Q.GEN `restored`
              (Q.INST [`fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n fmp`,
                       `inst` |-> `EL s.vs_inst_idx bb.bb_instructions`]
                 fmp_stage_kept_mem)) >>
    disch_then (drule_at (Pat `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
    impl_tac >- gvs[] >>
    simp[])
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 2000127 proof
Proof
  (* A global non-entry root contributes zero at every other label. *)
  `!infos ctx fn lbl bb idx.
     lookup_block lbl fn.fn_blocks = SOME bb ==>
     fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx =
     fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (if fn_is_context_entry ctx fn then
          case (fmp_stage_root infos ctx fn, fmp_entry_root_blocks infos fn) of
            (SOME (entry,p), SOME labels) =>
              if MEM lbl labels then
                SOME (lbl, if lbl = entry then p else phi_prefix_length bb.bb_instructions)
              else NONE
          | _ => NONE
        else fmp_stage_root infos ctx fn) lbl bb.bb_instructions idx` by
    (`!ls key (pos:string -> num). alist$ALOOKUP (MAP (\l. (l,pos l)) ls) key =
                  if MEM key ls then SOME (pos key) else NONE` by
       (Induct >> simp[alistTheory.ALOOKUP_def] >> metis_tac[]) >>
     rpt strip_tac >>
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
     qpat_x_assum `!ls key pos. _`
       (qspecl_then [`labels`, `lbl`, `\l. if l = rp0 then rp1 else
          case lookup_block l fn.fn_blocks of
            SOME b => phi_prefix_length b.bb_instructions | NONE => 0`] mp_tac) >>
     simp[fmp_stage_root_at_def, fmp_stage_roots_def] >>
     Cases_on `MEM lbl labels` >> simp[]) >>
  pop_assum $ mk_asm "insert_index" >>
  rpt strip_tac >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[o1_fn_shape_def, wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[active_inst_block_lookup] >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` (drule_then assume_tac) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   inst = EL s.vs_inst_idx bb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
  qabbrev_tac `plan = fmp_stage_plan infos ctx fn` >>
  qabbrev_tac `pos = fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl)
                       lbl bb.bb_instructions` >>
  qabbrev_tac `r:num = if (lbl,idx) IN FDOM plan then 1 else 0` >>
  `t.vs_inst_idx = pos idx + (if restored then r else 0)` by
    (Cases_on `restored` >> fs[Abbr `r`]) >>
  `!b j. lookup_block lbl fn'.fn_blocks = SOME b /\ t.vs_inst_idx = j /\
         j < LENGTH b.bb_instructions ==> ti = EL j b.bb_instructions` by
    (rpt gen_tac >> strip_tac >>
     `get_instruction b j = SOME ti` by gvs[] >>
     pop_assum mp_tac >> qpat_assum `j < LENGTH b.bb_instructions`
       (fn th => simp_tac bool_ss [get_instruction_def, th, optionTheory.SOME_11]) >>
     disch_then (ACCEPT_TAC o SYM)) >>
  pop_assum $ mk_asm "target_fetch" >>
  Cases_on `(~restored /\ r = 1) \/ MEM inst.inst_opcode [DALLOCA; RETPC_PARAM]`
  >- (qabbrev_tac `root = if fn_is_context_entry ctx fn then
        case (fmp_stage_root infos ctx fn, fmp_entry_root_blocks infos fn) of
          (SOME (entry,p), SOME labels) =>
            if MEM lbl labels then
              SOME (lbl, if lbl = entry then p else phi_prefix_length bb.bb_instructions)
            else NONE
        | _ => NONE
      else fmp_stage_root infos ctx fn` >>
      `pos idx + r < pos (SUC idx)` by
        simp[Abbr `pos`, Abbr `r`, fmp_cov_tidx_lt] >>
      `pos idx <= t.vs_inst_idx /\ t.vs_inst_idx < pos (SUC idx)` by
        (Cases_on `restored` >> fs[] >> decide_tac) >>
      `(t.vs_inst_idx = pos idx + r ==> MEM inst.inst_opcode [DALLOCA; RETPC_PARAM])` by
        (strip_tac >> Cases_on `restored` >> fs[]) >>
      `!j. pos j = fmp_stage_tidx plan root lbl bb.bb_instructions j` by
        (qunabbrev_tac `root` >> qunabbrev_tac `pos` >> qunabbrev_tac `plan` >>
         gen_tac >> asm "insert_index" irule >> simp[]) >>
      `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
           t.vs_inst_idx < LENGTH b.bb_instructions /\
           fmp_inserted_op (EL t.vs_inst_idx b.bb_instructions).inst_opcode` by
        (irule fmp_stage_inserted_at >>
         qexistsl_tac [`C`, `C'`, `D`, `bb`, `ctx`, `eom`, `fmp`, `fn`, `idx`,
                       `infos`, `plan`, `root`, `rpolicy`, `runner`, `vs`, `vs'`] >>
         qpat_x_assum `!j. pos j = _` (fn th => rewrite_tac[GSYM th]) >>
         qunabbrev_tac `r` >> Cases_on `idx = 0` >> gvs[Abbr `plan`, Abbr `root`]) >>
      `ti = EL t.vs_inst_idx b.bb_instructions` by
        (asm "target_fetch" irule >> simp[]) >>
      irule fmp_cov_quiet >> disj1_tac >>
      qpat_x_assum `ti = _` SUBST1_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
  `t.vs_inst_idx = pos idx + r` by
    (Cases_on `restored` >> Cases_on `(lbl,idx) IN FDOM plan` >> fs[Abbr `r`]) >>
  Cases_on `in_revert_forward fn s`
  >- (`?p j. revert_forward_pair bb p j /\ (idx = p \/ idx = j)` by
        (qpat_x_assum `in_revert_forward fn s` mp_tac >>
         simp[in_revert_forward_def, revert_forward_at_def, Abbr `lbl`, Abbr `idx`] >>
         metis_tac[]) >>
      `~((lbl,idx) IN FDOM plan)` by
        (simp[Abbr `plan`] >> metis_tac[fmp_cov_forward_no_plan]) >>
      `t.vs_inst_idx = pos idx` by fs[Abbr `r`] >>
      drule_all fmp_stage_forward_lift >> strip_tac >>
      pure_rewrite_tac[lowered_mem_ok_def] >> disj1_tac >>
      pure_rewrite_tac[in_revert_forward_def] >> qexists_tac `bb'` >>
      conj_tac >- (qpat_assum `t.vs_current_bb = lbl` SUBST1_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
      gvs[revert_forward_at_def, Abbr `pos`, Abbr `plan`] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`(EL idx bb.bb_instructions).inst_opcode = INVOKE` by metis_tac[] >>
      qabbrev_tac `root = if fn_is_context_entry ctx fn /\
                                  IS_SOME (fmp_stage_root infos ctx fn) then
          (case fmp_entry_root_blocks infos fn of
             NONE => NONE
           | SOME labels => if MEM lbl labels then
               SOME (lbl, if fn_entry_label fn = SOME lbl then
                 LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
                 else phi_prefix_length bb.bb_instructions) else NONE)
        else fmp_stage_root infos ctx fn` >>
      `pos idx = fmp_stage_tidx plan root lbl bb.bb_instructions idx` by
        (qunabbrev_tac `root` >> qunabbrev_tac `pos` >>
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
         simp[fmp_stage_root_def, AllCaseEqs()] >>
         rpt strip_tac >>
         qpat_x_assum `case FLOOKUP infos fn.fn_name of NONE => F | SOME info => _` mp_tac >>
         Cases_on `fmp_entry_root_blocks infos fn` >>
         Cases_on `FLOOKUP infos fn.fn_name` >> simp[]) >>
      drule_all fmp_stage_invoke_inst >> strip_tac >>
      qunabbrev_tac `root` >> qunabbrev_tac `r` >> qunabbrev_tac `plan` >>
      qpat_x_assum `pos idx = _` (fn th => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [GSYM th])) >>
      `ti = EL (pos idx + (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0))
                bb'.bb_instructions` by
        (asm "target_fetch" irule >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
      qpat_x_assum `ti = _` SUBST1_TAC >> irule fmp_cov_quiet >>
      disj2_tac >> pure_rewrite_tac[MEM] >> disj1_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  `pre_fmp_opcode inst.inst_opcode` by fs[pre_fmp_ops_def, EVERY_MEM] >>
  `~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by fs[] >>
  drule_all fmp_stage_kept_inst >> strip_tac >>
  (* The kept-fetch supplier compares the prefix against the rootless
     lowered index; before that prefix all instructions have width one. *)
  `i + shift = pos idx + r` by
    (reverse (Cases_on `fn_is_context_entry ctx fn`)
     >- (qunabbrev_tac `pos` >> qunabbrev_tac `r` >> qunabbrev_tac `plan` >>
         Cases_on `fmp_stage_root infos ctx fn`
         >- simp[fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
                 alistTheory.ALOOKUP_def] >>
         rename1 `fmp_stage_root infos ctx fn = SOME rp` >> PairCases_on `rp` >>
         Cases_on `lbl = rp0` >>
         simp[fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
              alistTheory.ALOOKUP_def]) >>
     `i = fmp_stage_tidx plan NONE lbl bb.bb_instructions idx + r` by
       simp[Abbr `plan`, Abbr `r`] >>
     qpat_x_assum `i = fmp_stage_tidx _ (if _ then _ else _) _ _ _ + _` kall_tac >>
     drule_all (Q.INST [`infos` |-> `infos`] fmp_control_source_root) >>
     disch_then assume_tac >>
     qabbrev_tac `rp = if fn_entry_label fn = SOME lbl then
         LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions)
         else phi_prefix_length bb.bb_instructions` >>
     reverse (Cases_on `?info labels. FLOOKUP infos fn.fn_name = SOME info /\
                  info.fi_needs_fmp /\ fmp_entry_root_blocks infos fn = SOME labels /\
                  MEM lbl labels`)
     >- (qunabbrev_tac `pos` >> simp[]) >>
     `?layout. split_fmp_entry fn = SOME layout` by
       (qpat_assum `?info labels. FLOOKUP _ _ = _ /\ _` strip_assume_tac >>
        drule fmpStageControlLayoutTheory.fmp_control_rewrite >>
        disch_then (drule_then mp_tac) >> metis_tac[]) >>
     pop_assum strip_assume_tac >>
     `fmp_stage_root_at infos ctx fn lbl = SOME (lbl,rp)` by simp[] >>
     `shift = if rp <= i then 1 else 0` by simp[] >>
     `pos idx = fmp_stage_tidx plan NONE lbl bb.bb_instructions idx +
                    (if rp <= idx then 1 else 0)` by
       simp[Abbr `pos`, fmp_stage_tidx_def] >>
     Cases_on `rp <= idx`
     >- (`idx <= fmp_stage_tidx plan NONE lbl bb.bb_instructions idx` by
           irule fmp_control_tidx_lower >>
         `rp <= i` by decide_tac >> simp[] >> decide_tac) >>
     `!j. j <= idx ==> ~((lbl,j) IN FDOM plan) /\
                        (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
       (rpt gen_tac >> strip_tac >> `j < rp` by decide_tac >>
        `is_param_opcode (EL j bb.bb_instructions).inst_opcode \/
         (EL j bb.bb_instructions).inst_opcode = PHI` by
          (qpat_x_assum `j < rp` mp_tac >> simp[Abbr `rp`] >>
           Cases_on `fn_entry_label fn = SOME lbl`
           >- (Cases_on `layout` >> drule_all fmp_control_entry_prefix >>
               strip_tac >> fs[EVERY_EL, EL_APPEND1]) >>
           metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi]) >>
        (conj_tac
         >- (strip_tac >> `((lbl,j) IN FDOM (fmp_stage_plan infos ctx fn))` by
               fs[Abbr `plan`] >>
             drule_all fmp_stage_plan_point >> strip_tac >>
             drule fmpStepReclaimTheory.fmp_reclaim_point_not_prefix >>
             fs[is_param_opcode_iff]) >>
         fs[is_param_opcode_iff])) >>
     `fmp_stage_tidx plan NONE lbl bb.bb_instructions idx = idx` by
       (simp_tac bool_ss [fmp_stage_tidx_def, optionTheory.option_case_def,
                          arithmeticTheory.ADD_0] >>
        irule fmp_control_width_one >> rw[] >>
        first_x_assum (qspec_then `j` mp_tac) >> simp[]) >>
     `~((lbl,idx) IN FDOM plan)` by simp[] >>
     `r = 0` by simp[Abbr `r`] >>
     `i = idx` by decide_tac >> simp[]) >>
  `t.vs_inst_idx = i + shift` by metis_tac[] >>
  `ti = EL (i + shift) bb'.bb_instructions` by
    (asm "target_fetch" irule >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  `ti = inst` by metis_tac[] >>
  qpat_x_assum `ti = inst` SUBST1_TAC >>
  Cases_on `inst.inst_opcode = PHI`
  >- (irule fmp_cov_quiet >> simp[]) >>
  pure_rewrite_tac[lowered_mem_ok_def] >> disj2_tac >>
  qpat_x_assum `w2n t.vs_initial_fmp = _` SUBST1_TAC >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI]` by fs[] >>
  irule fmp_stage_kept_mem >> metis_tac[]
QED
*)
Theorem fmp_cov_point_mem[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\
  fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom restored
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' ti t ==>
  lowered_mem_ok eom (w2n t.vs_initial_fmp) C' fn' ti t
Proof
  (* A global non-entry root contributes zero at every other label. *)
  `!infos ctx fn lbl bb idx.
     lookup_block lbl fn.fn_blocks = SOME bb ==>
     fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx =
     fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (if fn_is_context_entry ctx fn then
          case (fmp_stage_root infos ctx fn, fmp_entry_root_blocks infos (strip_dalloca_restores fn)) of
            (SOME (entry,p), SOME labels) =>
              if MEM lbl labels then
                SOME (lbl, if lbl = entry then p else phi_prefix_length bb.bb_instructions)
              else NONE
          | _ => NONE
        else fmp_stage_root infos ctx fn) lbl bb.bb_instructions idx` by
    (`!ls key (pos:string -> num). alist$ALOOKUP (MAP (\l. (l,pos l)) ls) key =
                  if MEM key ls then SOME (pos key) else NONE` by
       (Induct >> simp[alistTheory.ALOOKUP_def] >> metis_tac[]) >>
     rpt strip_tac >>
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
     qpat_x_assum `!ls key pos. _`
       (qspecl_then [`labels`, `lbl`, `\l. if l = rp0 then rp1 else
          case lookup_block l fn.fn_blocks of
            SOME b => phi_prefix_length b.bb_instructions | NONE => 0`] mp_tac) >>
     simp[fmp_stage_root_at_def, fmp_stage_roots_def] >>
     Cases_on `MEM lbl labels` >> simp[]) >>
  pop_assum $ mk_asm "insert_index" >>
  rpt strip_tac >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[o1_fn_shape_def, wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[active_inst_block_lookup] >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` (drule_then assume_tac) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   inst = EL s.vs_inst_idx bb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
  qabbrev_tac `plan = fmp_stage_plan infos ctx fn` >>
  qabbrev_tac `pos = fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl)
                       lbl bb.bb_instructions` >>
  qabbrev_tac `r:num = if (lbl,idx) IN FDOM plan then 1 else 0` >>
  `t.vs_inst_idx = pos idx + (if restored then r else 0)` by
    (Cases_on `restored` >> fs[Abbr `r`]) >>
  `!b j. lookup_block lbl fn'.fn_blocks = SOME b /\ t.vs_inst_idx = j /\
         j < LENGTH b.bb_instructions ==> ti = EL j b.bb_instructions` by
    (rpt gen_tac >> strip_tac >>
     `get_instruction b j = SOME ti` by gvs[] >>
     pop_assum mp_tac >> qpat_assum `j < LENGTH b.bb_instructions`
       (fn th => simp_tac bool_ss [get_instruction_def, th, optionTheory.SOME_11]) >>
     disch_then (ACCEPT_TAC o SYM)) >>
  pop_assum $ mk_asm "target_fetch" >>
  Cases_on `(~restored /\ r = 1) \/ MEM inst.inst_opcode [DALLOCA; RETPC_PARAM]`
  >- (qabbrev_tac `root = if fn_is_context_entry ctx fn then
        case (fmp_stage_root infos ctx fn, fmp_entry_root_blocks infos (strip_dalloca_restores fn)) of
          (SOME (entry,p), SOME labels) =>
            if MEM lbl labels then
              SOME (lbl, if lbl = entry then p else phi_prefix_length bb.bb_instructions)
            else NONE
        | _ => NONE
      else fmp_stage_root infos ctx fn` >>
      `inst.inst_opcode <> SETFMP` by
        (strip_tac >> gvs[Abbr `r`] >>
         qpat_assum `(if _ then 1 else 0) = 1` mp_tac >>
         IF_CASES_TAC >> simp[] >>
         fs[Abbr `plan`] >> drule_all fmp_stage_plan_point >>
         simp[fmp_is_reclaim_point_def, fmp_callee_info_def, fmp_invoke_target_def]) >>
      `pos idx + r < pos (SUC idx)` by
        (mp_tac (Q.INST [`plan` |-> `plan`, `root` |-> `fmp_stage_root_at infos ctx fn lbl`,
                         `lbl` |-> `lbl`, `insts` |-> `bb.bb_instructions`, `idx` |-> `idx`]
                  fmp_cov_tidx_lt) >>
         simp[Abbr `pos`, Abbr `r`, arithmeticTheory.ADD_COMM] >>
         metis_tac[]) >>
      `pos idx <= t.vs_inst_idx /\ t.vs_inst_idx < pos (SUC idx)` by
        (Cases_on `restored` >> fs[] >> decide_tac) >>
      `(t.vs_inst_idx = pos idx + r ==> MEM inst.inst_opcode [DALLOCA; RETPC_PARAM])` by
        (strip_tac >> Cases_on `restored` >> fs[]) >>
      `!j. pos j = fmp_stage_tidx plan root lbl bb.bb_instructions j` by
        (qunabbrev_tac `root` >> qunabbrev_tac `pos` >> qunabbrev_tac `plan` >>
         gen_tac >> asm "insert_index" irule >> simp[]) >>
      `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
           t.vs_inst_idx < LENGTH b.bb_instructions /\
           fmp_inserted_op (EL t.vs_inst_idx b.bb_instructions).inst_opcode` by
        (irule fmp_stage_inserted_at >>
         qexistsl_tac [`C`, `C'`, `D`, `bb`, `ctx`, `eom`, `fmp`, `fn`, `idx`,
                       `infos`, `plan`, `root`, `rpolicy`, `runner`, `vs`, `vs'`] >>
         qpat_x_assum `!j. pos j = _` (fn th => rewrite_tac[GSYM th]) >>
         qunabbrev_tac `r` >> Cases_on `idx = 0` >> gvs[Abbr `plan`, Abbr `root`]) >>
      `ti = EL t.vs_inst_idx b.bb_instructions` by
        (asm "target_fetch" irule >> simp[]) >>
      irule fmp_cov_quiet >> disj1_tac >>
      qpat_x_assum `ti = _` SUBST1_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
  `t.vs_inst_idx = pos idx + r` by
    (Cases_on `restored` >> Cases_on `(lbl,idx) IN FDOM plan` >> fs[Abbr `r`]) >>
  Cases_on `in_revert_forward fn s`
  >- (`?p j. revert_forward_pair bb p j /\ (idx = p \/ idx = j)` by
        (qpat_x_assum `in_revert_forward fn s` mp_tac >>
         simp[in_revert_forward_def, revert_forward_at_def, Abbr `lbl`, Abbr `idx`] >>
         metis_tac[]) >>
      `~((lbl,idx) IN FDOM plan)` by
        (simp[Abbr `plan`] >> metis_tac[fmp_cov_forward_no_plan]) >>
      `t.vs_inst_idx = pos idx` by fs[Abbr `r`] >>
      drule_all fmp_stage_forward_lift >> strip_tac >>
      pure_rewrite_tac[lowered_mem_ok_def] >> disj1_tac >>
      pure_rewrite_tac[in_revert_forward_def] >> qexists_tac `bb'` >>
      conj_tac >- (qpat_assum `t.vs_current_bb = lbl` SUBST1_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
      gvs[revert_forward_at_def, Abbr `pos`, Abbr `plan`] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`(EL idx bb.bb_instructions).inst_opcode = INVOKE` by metis_tac[] >>
      qabbrev_tac `root = if fn_is_context_entry ctx fn /\
                                  IS_SOME (fmp_stage_root infos ctx fn) then
          (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
             NONE => NONE
           | SOME labels => if MEM lbl labels then
               SOME (lbl, if fn_entry_label fn = SOME lbl then
                 LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
                 else phi_prefix_length bb.bb_instructions) else NONE)
        else fmp_stage_root infos ctx fn` >>
      `pos idx = fmp_stage_tidx plan root lbl bb.bb_instructions idx` by
        (qunabbrev_tac `root` >> qunabbrev_tac `pos` >>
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
         simp[fmp_stage_root_def, AllCaseEqs()] >>
         rpt strip_tac >>
         qpat_x_assum `case FLOOKUP infos fn.fn_name of NONE => F | SOME info => _` mp_tac >>
         Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >>
         Cases_on `FLOOKUP infos fn.fn_name` >> simp[]) >>
      drule_all fmp_stage_invoke_inst >> strip_tac >>
      qunabbrev_tac `root` >> qunabbrev_tac `r` >> qunabbrev_tac `plan` >>
      qpat_x_assum `pos idx = _` (fn th => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [GSYM th])) >>
      `ti = EL (pos idx + (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0))
                bb'.bb_instructions` by
        (asm "target_fetch" irule >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
      qpat_x_assum `ti = _` SUBST1_TAC >> irule fmp_cov_quiet >>
      disj2_tac >> pure_rewrite_tac[MEM] >> disj1_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  `pre_fmp_opcode inst.inst_opcode` by fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
  `~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by fs[] >>
  drule_all fmp_stage_kept_inst >> strip_tac >>
  (* The kept-fetch supplier compares the prefix against the rootless
     lowered index; before that prefix all instructions have width one. *)
  `i + shift = pos idx + r` by
    (reverse (Cases_on `fn_is_context_entry ctx fn`)
     >- (qunabbrev_tac `pos` >> qunabbrev_tac `r` >> qunabbrev_tac `plan` >>
         Cases_on `fmp_stage_root infos ctx fn`
         >- simp[fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
                 alistTheory.ALOOKUP_def] >>
         rename1 `fmp_stage_root infos ctx fn = SOME rp` >> PairCases_on `rp` >>
         Cases_on `lbl = rp0` >>
         simp[fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
              alistTheory.ALOOKUP_def]) >>
     `i = fmp_stage_tidx plan NONE lbl bb.bb_instructions idx + r` by
       simp[Abbr `plan`, Abbr `r`] >>
     qpat_x_assum `i = fmp_stage_tidx _ (if _ then _ else _) _ _ _ + _` kall_tac >>
     drule_all (Q.INST [`infos` |-> `infos`] fmp_control_source_root) >>
     disch_then assume_tac >>
     qabbrev_tac `rp = if fn_entry_label fn = SOME lbl then
         LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions)
         else phi_prefix_length bb.bb_instructions` >>
     reverse (Cases_on `?info labels. FLOOKUP infos fn.fn_name = SOME info /\
                  info.fi_needs_fmp /\ fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
                  MEM lbl labels`)
     >- (qunabbrev_tac `pos` >> simp[]) >>
     `?layout. split_fmp_entry fn = SOME layout` by
       (qpat_assum `?info labels. FLOOKUP _ _ = _ /\ _` strip_assume_tac >>
        drule fmpStageControlLayoutTheory.fmp_control_rewrite >>
        disch_then (drule_then mp_tac) >> metis_tac[]) >>
     pop_assum strip_assume_tac >>
     `fmp_stage_root_at infos ctx fn lbl = SOME (lbl,rp)` by simp[] >>
     `shift = if rp <= i then 1 else 0` by simp[] >>
     `pos idx = fmp_stage_tidx plan NONE lbl bb.bb_instructions idx +
                    (if rp <= idx then 1 else 0)` by
       simp[Abbr `pos`, fmp_stage_tidx_def] >>
     Cases_on `rp <= idx`
     >- (`idx <= fmp_stage_tidx plan NONE lbl bb.bb_instructions idx` by
           irule fmp_control_tidx_lower >>
         `rp <= i` by decide_tac >> simp[] >> decide_tac) >>
     `!j. j <= idx ==> ~((lbl,j) IN FDOM plan) /\
                        (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
       (rpt gen_tac >> strip_tac >> `j < rp` by decide_tac >>
        `is_param_opcode (EL j bb.bb_instructions).inst_opcode \/
         (EL j bb.bb_instructions).inst_opcode = PHI` by
          (qpat_x_assum `j < rp` mp_tac >> simp[Abbr `rp`] >>
           Cases_on `fn_entry_label fn = SOME lbl`
           >- (Cases_on `layout` >> drule_all fmp_control_entry_prefix >>
               strip_tac >> fs[EVERY_EL, EL_APPEND1]) >>
           metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi]) >>
        (conj_tac
         >- (strip_tac >> `((lbl,j) IN FDOM (fmp_stage_plan infos ctx fn))` by
               fs[Abbr `plan`] >>
             drule_all fmp_stage_plan_point >> strip_tac >>
             drule fmpStepReclaimTheory.fmp_reclaim_point_not_prefix >>
             fs[is_param_opcode_iff]) >>
         fs[is_param_opcode_iff])) >>
     `fmp_stage_tidx plan NONE lbl bb.bb_instructions idx = idx` by
       (simp_tac bool_ss [fmp_stage_tidx_def, optionTheory.option_case_def,
                          arithmeticTheory.ADD_0] >>
        irule fmp_control_width_one >> rw[] >>
        first_x_assum (qspec_then `j` mp_tac) >> simp[]) >>
     `~((lbl,idx) IN FDOM plan)` by simp[] >>
     `r = 0` by simp[Abbr `r`] >>
     `i = idx` by decide_tac >> simp[]) >>
  `t.vs_inst_idx = i + shift` by metis_tac[] >>
  `ti = EL (i + shift) bb'.bb_instructions` by
    (asm "target_fetch" irule >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  `ti = inst` by metis_tac[] >>
  qpat_x_assum `ti = inst` SUBST1_TAC >>
  Cases_on `inst.inst_opcode = PHI`
  >- (irule fmp_cov_quiet >> simp[]) >>
  pure_rewrite_tac[lowered_mem_ok_def] >> disj2_tac >>
  qpat_x_assum `w2n t.vs_initial_fmp = _` SUBST1_TAC >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI]` by fs[] >>
  irule fmp_stage_kept_mem >> metis_tac[]
QED

Theorem fmp_cov_mem:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp_cov D C C' vs vs' fmp eom stk' fn' t /\ active_inst fn' ti t ==>
  lowered_mem_fact eom C' fn' ti t
Proof
  rw[fmp_cov_def, lowered_mem_fact_def]
  >- (Cases_on `t.vs_inst_idx = t1.vs_inst_idx`
      >- (`t1 = t` by
            (qpat_x_assum `!k. fmp_target_run _ _ _ _ _ _` (qspec_then `0` mp_tac) >>
             simp[] >> strip_tac >> drule fmp_target_run_zero >> simp[]) >>
          qpat_x_assum `t1 = t` SUBST_ALL_TAC >>
          drule_all fmp_cov_point_mem >> simp[]) >>
      drule_all fmp_cov_target_labels >> strip_tac >>
      `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
            get_instruction bt t.vs_inst_idx = SOME ti` by
        metis_tac[active_inst_block_lookup] >>
      qpat_x_assum `!i. _ <= i /\ _ ==> _` (qspec_then `t.vs_inst_idx` mp_tac) >>
      simp[] >> strip_tac >>
      irule fmp_cov_quiet >> gvs[get_instruction_def]) >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[active_inst_block_lookup] >>
  gvs[] >> irule fmp_cov_tail_mem >> metis_tac[]
QED
