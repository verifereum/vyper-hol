Theory o2FmpHandoffDynWalk
Ancestors
  o2FmpHandoffDynBlock o2FmpHandoffDynTransfer o2FmpHandoffDynRoots
  o2FmpHandoffDynTrace o2FmpHandoffDynMap o2FmpHandoffDynSep
  o2FmpHandoffFrame o2FmpHandoffOrdinary o2FmpSourceSites
  o2FrameRunner o2FmpHandoffProof gasOracleReplay
  o2FmpLoweringHandoffDefs fmpRestoreCheck
  dftGasFromListTraceDefs contextActiveInstProps contextCodegenRel
  fmpStageFmpStepsLive fmpStageFocus fmpStageRel
  venomInst venomState venomWf venomExecSemantics venomExecProps
  runInstsProps venomInstProps memLocDefs ptrDiscipline finite_map arithmetic rich_list list

Definition fmp_dyn_block_map_input_def:
  fmp_dyn_block_map_input fr D bb d fuel vs rest k pt rmap <=>
    fmp_dyn_block_point fr D bb pt /\
    k <= LENGTH vs /\
    DROP k vs =
      o2DynRootsDefs$frame_visits []
        (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb pt.fdp_target) ++ rest /\
    (rest <> [] ==> ?w. exec_block fuel fr.hfr_target bb pt.fdp_target = OK w /\ ~w.vs_halted) /\
    fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs k) rmap /\
    FDOM rmap = FDOM (o2DynRootsDefs$roots_at vs k).re_sites
End

Triviality fmp_dyn_source_opcode:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn i (fmp_handoff_align s t) t ==>
  i.inst_opcode <> BUMP
Proof
  strip_tac >> drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `MEM i (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  qpat_assum `pre_fmp_syntax_ok _`
    (mp_tac o Q.SPEC `i` o SRULE [pre_fmp_syntax_ok_def, LET_THM, EVERY_MEM]) >>
  simp[pre_fmp_opcode_def] >> strip_tac >> simp[]
QED

Theorem fmp_dyn_kept_next_visit:
  wf_function fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\ ~is_terminator i.inst_opcode /\
  t.vs_inst_idx = SUC s.vs_inst_idx ==>
  ?inst rest.
    o2DynRootsDefs$frame_visits [] (trace_block [] d fuel ctx fn bb t) =
      (([],d,inst.inst_id),fn,inst,t) :: rest
Proof
  strip_tac >>
  `bb_well_formed bb` by
    metis_tac[wf_function_def, EVERY_MEM, lookup_block_MEM] >>
  `t.vs_inst_idx < LENGTH bb.bb_instructions` by
    (gvs[get_instruction_def, AllCaseEqs()] >> metis_tac[non_terminator_not_last]) >>
  `get_instruction bb t.vs_inst_idx = SOME (EL t.vs_inst_idx bb.bb_instructions)` by
    simp[get_instruction_def] >>
  drule_then (qspecl_then [`[]`, `fuel`, `fn`, `d`, `ctx`] assume_tac) fmp_dyn_trace_block >>
  simp[]
QED

Theorem fmp_dyn_drop_cons:
  DROP k vs = v::rest ==>
  k < LENGTH vs /\ DROP (SUC k) vs = rest /\ EL k vs = v
Proof
  strip_tac >>
  `k < LENGTH vs` by
    (qpat_assum `DROP k vs = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[] >> decide_tac) >>
  simp[] >> conj_tac
  >- (qpat_assum `DROP k vs = _` (mp_tac o Q.AP_TERM `DROP 1`) >>
      simp[DROP_DROP_T, ADD1]) >>
  qpat_assum `DROP k vs = _` (mp_tac o Q.AP_TERM `EL 0`) >>
  simp[EL_DROP]
QED

Theorem fmp_dyn_block_map_ordinary:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn \/
   LENGTH (fn_user_param_insts fr.hfr_fn) <= LENGTH fr.hfr_params) /\
  fmp_dyn_block_map_input fr D bb d fuel vs rest k pt rmap /\
  ~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source /\
  ~in_revert_forward fr.hfr_fn pt.fdp_source /\
  ~MEM pt.fdp_inst.inst_opcode [SETFMP; DALLOCA; INVOKE; RETPC_PARAM] /\
  ~is_terminator pt.fdp_inst.inst_opcode /\
  (!m next mapp.
    next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
    next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
    (!w. exec_block fuel fr.hfr_target bb pt.fdp_target = OK w /\ ~w.vs_halted ==>
         exec_block fuel fr.hfr_target bb next.fdp_target = OK w) /\
    fmp_dyn_block_map_input fr D bb d fuel vs rest m next mapp ==>
    fmp_dyn_mapped_suffix fr D vs m next mapp) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_dyn_block_map_input _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_dyn_block_map_input_def]) >>
  qpat_assum `fmp_dyn_block_point _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def]) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  `get_instruction bb pt.fdp_target.vs_inst_idx = SOME pt.fdp_inst` by
    metis_tac[fmp_dyn_kept_fetch] >>
  `pt.fdp_inst.inst_opcode <> BUMP` by metis_tac[fmp_dyn_source_opcode] >>
  `fmp_dyn_visit fr D pt (([] : (num # num) list,d,pt.fdp_inst.inst_id),fr.hfr_fn',pt.fdp_inst,pt.fdp_target)` by
    simp[fmp_dyn_visit_def] >>
  drule_all fmp_dyn_block_ordinary_sites >>
  disch_then (qspecl_then [`fuel`, `d`] strip_assume_tac)
  >- (`rest = []` by metis_tac[] >>
      `DROP k vs = [(([],d,pt.fdp_inst.inst_id),fr.hfr_fn',pt.fdp_inst,pt.fdp_target)]` by simp[] >>
      drule fmp_dyn_drop_cons >> strip_tac >>
      `LENGTH vs = SUC k` by
        (qpat_assum `DROP k vs = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[] >> decide_tac) >>
      irule (Q.INST [`next` |-> `pt`, `ev` |-> `([],d,pt.fdp_inst.inst_id)`]
        fmp_dyn_mapped_suffix_kept) >>
      simp[fmp_dyn_mapped_suffix_end, o2FmpLoweringHandoffDefsTheory.gen_demanded_def] >> rpt strip_tac >> decide_tac) >>
  qabbrev_tac `next = pt with <|
    fdp_prefix := pt.fdp_prefix ++
      gas_prefix (if pt.fdp_inst.inst_opcode = GAS then 1 else 0) pt.fdp_target.vs_gas_readings;
    fdp_prov := step_prov fr.hfr_params pt.fdp_prov pt.fdp_inst u;
    fdp_taint := step_taint pt.fdp_inst (fmp_handoff_align pt.fdp_source pt.fdp_target) u pt.fdp_taint;
    fdp_inst := j; fdp_source := u with <|vs_inst_idx := SUC pt.fdp_source.vs_inst_idx;
      vs_gas_readings := DROP (if pt.fdp_inst.inst_opcode = GAS then 1 else 0) pt.fdp_source.vs_gas_readings|>;
    fdp_target := v |>` >>
  `fmp_dyn_block_point fr D bb next` by
    (simp[fmp_dyn_block_point_def,Abbr `next`] >>
     qpat_assum `fmp_handoff_point fr D _ _ _ _ _ _ j b bb _ v`
       (mp_tac o MATCH_MP o2FmpHandoffProofTheory.fmp_handoff_point_readings) >>
     simp[] >> metis_tac[]) >>
  `DROP k vs =
    (([],d,pt.fdp_inst.inst_id),fr.hfr_fn',pt.fdp_inst,pt.fdp_target) ::
    (o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb v) ++ rest)` by
    simp[] >>
  drule fmp_dyn_drop_cons >> strip_tac >>
  mp_tac (Q.INST [`t` |-> `v`, `ctx` |-> `fr.hfr_target`, `fn` |-> `fr.hfr_fn'`,
     `s` |-> `pt.fdp_target`, `i` |-> `pt.fdp_inst`] fmp_dyn_kept_next_visit) >> simp[] >>
  disch_then (qx_choosel_then [`i'`,`tail`] assume_tac) >>
  `SUC k < LENGTH vs /\ EL (SUC k) vs = (([],d,i'.inst_id),fr.hfr_fn',i',v)` by
    (`DROP (SUC k) vs = (([],d,i'.inst_id),fr.hfr_fn',i',v)::(tail ++ rest)` by simp[] >>
     drule fmp_dyn_drop_cons >> simp[]) >>
  `o2DynRootsDefs$dyn_alloc_site pt.fdp_inst pt.fdp_target = NONE` by
    fs[o2DynRootsDefsTheory.dyn_alloc_site_def, MEM] >>
  `pt.fdp_inst.inst_opcode <> SETFMP` by fs[MEM] >>
  `fmp_dyn_generation_map fr next (o2DynRootsDefs$roots_at vs (SUC k)) rmap /\
   !g. fmp_dyn_live_generation fr next (o2DynRootsDefs$roots_at vs (SUC k)) g ==>
       fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) g` by
    (mp_tac (Q.INST [`ev` |-> `([],d,pt.fdp_inst.inst_id)`,
      `ev'` |-> `([],d,i'.inst_id)`, `inst'` |-> `i'`, `post` |-> `u`,
      `bb` |-> `bb`] fmp_dyn_kept_map_suc) >>
     simp[Abbr `next`]) >>
  `(o2DynRootsDefs$roots_at vs (SUC k)).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites` by
    (mp_tac (Q.INST [`ev` |-> `([],d,pt.fdp_inst.inst_id)`, `ev'` |-> `([],d,i'.inst_id)`,
      `inst` |-> `pt.fdp_inst`, `inst'` |-> `i'`, `s` |-> `pt.fdp_target`,
      `t` |-> `v`, `fn` |-> `fr.hfr_fn'`] fmp_dyn_roots_at_in_block) >>
     simp[o2DynRootsDefsTheory.gen_step_def]) >>
  `fmp_dyn_block_map_input fr D bb d fuel vs rest (SUC k) next rmap` by
    (simp[fmp_dyn_block_map_input_def, Abbr `next`] >>
     metis_tac[]) >>
  qpat_assum `!m next mapp. _` (qspecl_then [`SUC k`,`next`,`rmap`] mp_tac) >>
  impl_tac >- (simp[Abbr `next`] >> metis_tac[]) >> strip_tac >>
  irule (Q.INST [`ev` |-> `([],d,pt.fdp_inst.inst_id)`] fmp_dyn_mapped_suffix_kept) >>
  simp[] >> metis_tac[]
QED

Theorem fmp_dyn_block_map_setfmp:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_dyn_block_map_input fr D bb d fuel vs rest k pt rmap /\
  ~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source /\
  ~in_revert_forward fr.hfr_fn pt.fdp_source /\
  pt.fdp_inst.inst_opcode = SETFMP /\
  (!m next mapp.
    next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
    next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx /\
    (!w. exec_block fuel fr.hfr_target bb pt.fdp_target = OK w /\ ~w.vs_halted ==>
         exec_block fuel fr.hfr_target bb next.fdp_target = OK w) /\
    fmp_dyn_block_map_input fr D bb d fuel vs rest m next mapp ==>
    fmp_dyn_mapped_suffix fr D vs m next mapp) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_dyn_block_map_input _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_dyn_block_map_input_def]) >>
  qpat_assum `fmp_dyn_block_point _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def]) >>
  `MEM pt.fdp_inst.inst_opcode [DALLOCA; RETPC_PARAM; SETFMP]` by simp[] >>
  drule_all fmp_dyn_fmp_op_source_ok >>
  disch_then (qx_choose_then `u` assume_tac) >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  drule_all fmp_handoff_source_restore_ordinary_sites >>
  disch_then (qx_choosel_then [`sm1`,`j`] strip_assume_tac) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ pt.fdp_inst _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  `step_inst 0 fr.hfr_source pt.fdp_inst pt.fdp_source =
     OK (u with vs_gas_readings := pt.fdp_source.vs_gas_readings)` by
    (mp_tac (Q.INST [`del` |-> `\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,
       `C` |-> `fr.hfr_source`, `fn` |-> `fr.hfr_fn`, `gs` |-> `fr.hfr_filling`,
       `p` |-> `pt.fdp_prefix`, `s` |-> `pt.fdp_source`, `t` |-> `pt.fdp_target`,
       `b` |-> `b`, `i` |-> `pt.fdp_inst`] frame_local_replay) >>
     simp[GSYM fmp_handoff_align_def] >>
     Cases_on `step_inst 0 fr.hfr_source pt.fdp_inst pt.fdp_source` >>
     fs[stateEquivTheory.lift_result_def,fmp_handoff_align_def]) >>
  `frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
      fr.hfr_source fr.hfr_fn fr.hfr_filling pt.fdp_prefix
      (u with <|vs_inst_idx := SUC pt.fdp_source.vs_inst_idx;
                vs_gas_readings := pt.fdp_source.vs_gas_readings|>) pt.fdp_target` by
    (mp_tac (Q.SPECL [`\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,
       `fr.hfr_source`, `fr.hfr_fn`, `fr.hfr_filling`, `pt.fdp_prefix`,
       `pt.fdp_source`, `pt.fdp_target`, `b`, `pt.fdp_inst`,
       `u with vs_gas_readings := pt.fdp_source.vs_gas_readings`, `pt.fdp_target`]
       (CONJUNCT1 frame_gas_link_step)) >> simp[is_terminator_def]) >>
  qabbrev_tac `next = pt with <|fdp_sites := sm1;
    fdp_inst := j; fdp_source := u with <|vs_inst_idx := SUC pt.fdp_source.vs_inst_idx;
      vs_gas_readings := pt.fdp_source.vs_gas_readings|>;
    fdp_prov := step_prov fr.hfr_params pt.fdp_prov pt.fdp_inst u;
    fdp_taint := step_taint pt.fdp_inst (fmp_handoff_align pt.fdp_source pt.fdp_target) u pt.fdp_taint|>` >>
  `fmp_dyn_block_point fr D bb next` by
    (simp[fmp_dyn_block_point_def, Abbr `next`] >> qexists_tac `b` >>
     qpat_assum `fmp_handoff_point fr D _ _ _ _ _ _ j b bb _ _`
       (mp_tac o MATCH_MP fmp_handoff_point_readings) >> simp[]) >>
  `next.fdp_source.vs_current_bb = pt.fdp_source.vs_current_bb /\
    next.fdp_source.vs_inst_idx = SUC pt.fdp_source.vs_inst_idx` by simp[Abbr `next`] >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ pt.fdp_inst _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  `fmp_handoff_frame_pre fr next.fdp_restored D next.fdp_prefix next.fdp_sites
     next.fdp_lo next.fdp_floor next.fdp_prov next.fdp_taint next.fdp_inst
     (fmp_handoff_align next.fdp_source next.fdp_target) next.fdp_target` by
    (qpat_assum `fmp_dyn_block_point fr D bb next`
       (mp_tac o REWRITE_RULE [fmp_dyn_block_point_def,fmp_handoff_point_def]) >> simp[]) >>
  `fmp_dyn_generation_map fr next (o2DynRootsDefs$roots_at vs k) rmap /\
    !g. fmp_dyn_live_generation fr next (o2DynRootsDefs$roots_at vs k) g <=>
        fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) g` by
    (mp_tac (Q.INST [`R` |-> `o2DynRootsDefs$roots_at vs k`, `post` |-> `u`,
      `bb` |-> `b`] fmp_dyn_erased_restore_preserves_map) >>
     impl_tac >- (simp[] >> simp[Abbr `next`]) >> simp[]) >>
  qpat_assum `!m next mapp. _` (qspecl_then [`k`,`next`,`rmap`] mp_tac) >>
  impl_tac >- simp[fmp_dyn_block_map_input_def, Abbr `next`] >>
  simp[fmp_dyn_mapped_suffix_def] >> metis_tac[]
QED

Theorem fmp_dyn_block_map_initial:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  fmp_dyn_block_point fr D bb pt /\
  (t = pt.fdp_target \/
   ?id bound. get_instruction bb t.vs_inst_idx =
     SOME (mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]) /\
     !k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name t 1 pt.fdp_target) /\
  k <= LENGTH vs /\
  DROP k vs =
    o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb t) ++ rest /\
  (rest <> [] ==> ?w. exec_block fuel fr.hfr_target bb t = OK w /\ ~w.vs_halted) /\
  fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs k) rmap /\
  FDOM rmap = FDOM (o2DynRootsDefs$roots_at vs k).re_sites /\
  (!j. exec_block fuel fr.hfr_target bb t = exec_block fuel fr.hfr_target bb pt.fdp_target /\
       fmp_dyn_block_map_input fr D bb d fuel vs rest j pt rmap ==>
       fmp_dyn_mapped_suffix fr D vs j pt rmap) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `t = pt.fdp_target \/ _` strip_assume_tac
  >- (qpat_x_assum `t = pt.fdp_target` SUBST_ALL_TAC >>
      first_x_assum irule >> simp[fmp_dyn_block_map_input_def]) >>
  qpat_assum `fmp_dyn_block_point fr D bb pt`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def]) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  qabbrev_tac `i = mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]` >>
  mp_tac (Q.INST [`id` |-> `id`, `bound` |-> `bound`, `t` |-> `t`, `bb` |-> `bb`,
    `fuel` |-> `fuel`, `d` |-> `d`] fmp_dyn_trace_initial_fmp) >>
  impl_tac >- simp[Abbr `i`] >>
  disch_then (qx_choose_then `visit` strip_assume_tac) >>
  `fmp_handoff_prefix fr bb t 1 pt.fdp_target 0` by
    (`TAKE 1 (DROP t.vs_inst_idx bb.bb_instructions) = [i]` by
       gvs[get_instruction_def, TAKE1_DROP] >>
     simp[fmp_handoff_prefix_def, Abbr `i`, is_terminator_def, mk_inst_def]) >>
  qpat_assum `!k. fmp_target_run _ _ _ _ _ _`
    (qspec_then `fuel` (strip_assume_tac o REWRITE_RULE [fmp_target_run_def])) >>
  `pt.fdp_target.vs_inst_idx = SUC t.vs_inst_idx /\
    pt.fdp_target.vs_current_bb = t.vs_current_bb /\
    ?u. step_inst fuel fr.hfr_target i t = OK u /\ pt.fdp_target = u with vs_inst_idx := SUC t.vs_inst_idx` by
    (gvs[get_instruction_def, TAKE1_DROP, run_insts_singleton, AllCaseEqs(), ADD1] >>
     metis_tac[lookup_block_label]) >>
  `visit = (([] : (num # num) list,d,i.inst_id),fr.hfr_fn',i,t)` by
    (`~is_terminator i.inst_opcode` by simp[Abbr `i`, mk_inst_def, is_terminator_def] >>
     qpat_assum `get_instruction bb t.vs_inst_idx = SOME i`
       (mp_tac o Q.INST [`p` |-> `[]`, `fuel` |-> `fuel`, `fn` |-> `fr.hfr_fn'`,
         `d` |-> `d`, `ctx` |-> `fr.hfr_target`] o MATCH_MP fmp_dyn_trace_block) >>
     simp[ADD1]) >>
  `DROP k vs = visit :: (o2DynRootsDefs$frame_visits []
    (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb pt.fdp_target) ++ rest)` by simp[] >>
  drule fmp_dyn_drop_cons >> strip_tac >>
  mp_tac (Q.INST [`t` |-> `pt.fdp_target`, `ctx` |-> `fr.hfr_target`, `fn` |-> `fr.hfr_fn'`,
    `s` |-> `t`, `i` |-> `i`] fmp_dyn_kept_next_visit) >>
  simp[Abbr `i`, mk_inst_def, is_terminator_def] >>
  disch_then (qx_choosel_then [`i'`,`tail`] assume_tac) >>
  `SUC k < LENGTH vs /\ EL (SUC k) vs = (([],d,i'.inst_id),fr.hfr_fn',i',pt.fdp_target)` by
    (`DROP (SUC k) vs = (([],d,i'.inst_id),fr.hfr_fn',i',pt.fdp_target) :: (tail ++ rest)` by simp[] >>
     drule fmp_dyn_drop_cons >> simp[]) >>
  `~MEM fr.hfr_runner (fn_ir_vars fr.hfr_fn)` by
    (drule fmp_handoff_pre_reachable >> strip_tac >>
     `fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn'` by
       fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
     metis_tac[fmp_stage_runner_fresh]) >>
  `(o2DynRootsDefs$roots_at vs (SUC k)).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
    !v. MEM v (fn_ir_vars fr.hfr_fn) ==>
      FLOOKUP (o2DynRootsDefs$roots_at vs (SUC k)).re_vars v =
      FLOOKUP (o2DynRootsDefs$roots_at vs k).re_vars v` by
    (mp_tac (Q.INST [`next` |-> `pt`] fmp_dyn_map_after_fresh_prefix) >>
     impl_tac >-
       (simp[mk_inst_def, o2DynRootsDefsTheory.dyn_alloc_site_def] >>
        qpat_assum `visit = _` (fn eq => qpat_assum `fmp_dyn_visit fr D pt visit`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [eq, mk_inst_def]))) >>
     simp[]) >>
  `fmp_dyn_block_map_input fr D bb d fuel vs rest (SUC k) pt rmap` by
    (simp[fmp_dyn_block_map_input_def, fmp_dyn_generation_map_fresh] >>
     metis_tac[fmp_dyn_exec_prefix, LESS_IMP_LESS_OR_EQ, fmp_dyn_generation_map_fresh]) >>
  `fmp_dyn_mapped_suffix fr D vs (SUC k) pt rmap` by metis_tac[fmp_dyn_exec_prefix] >>
  `t <> pt.fdp_target` by metis_tac[DECIDE ``SUC n <> n``] >>
  mp_tac (Q.INST [`a` |-> `SUC k`, `ev` |-> `([],d,id)`, `next` |-> `pt`,
    `inst` |-> `mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]`, `s` |-> `t`]
    fmp_dyn_mapped_suffix_fresh) >>
  impl_tac >-
    (simp[mem_read_ops_def, mem_write_ops_def, mk_inst_def] >>
     conj_tac
     >- qpat_assum `visit = _` (fn eq => qpat_assum `fmp_dyn_visit fr D pt visit`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [eq, mk_inst_def])) >>
     conj_tac
     >- (mp_tac (Q.INST [`R` |-> `o2DynRootsDefs$roots_at vs k`,
           `R'` |-> `o2DynRootsDefs$roots_at vs (SUC k)`] fmp_dyn_generation_map_fresh) >>
         simp[]) >>
     qx_gen_tac `gen` >>
     mp_tac (Q.INST [`next` |-> `pt`, `R` |-> `o2DynRootsDefs$roots_at vs k`,
       `R'` |-> `o2DynRootsDefs$roots_at vs (SUC k)`] fmp_dyn_live_generations_cong) >>
     simp[]) >>
  simp[]
QED
