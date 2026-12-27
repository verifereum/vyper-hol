Theory o2FmpHandoffDynJump
Ancestors
  o2FmpHandoffDynWalk o2FmpHandoffDynBlock o2FmpHandoffDynTransfer
  o2FmpHandoffDynTrace o2FmpHandoffDynPhi o2FmpHandoffDynRoots o2FmpHandoffDynSep
  o2FmpHandoffFrame o2FmpHandoffOrdinary o2FmpSourceSites
  o2FmpLoweringHandoffDefs dftGasToListReplay
  fmpStageFmpStepsLive fmpStageFocus fmpStageRel fmpRestoreCheck
  contextCodegenRel ctxLookupAgreeHelpers ptrDiscipline decodeAbortDefs memLocDefs analysisSimDefs
  venomInst venomState venomWf venomExecSemantics venomExecProps runInstsProps
  finite_map arithmetic rich_list list

Triviality fmp_dyn_restore_visit_at_point:
  fmp_dyn_block_point fr D bb pt /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fmp_dyn_visit fr D other
    (([] : (num # num) list,d : num,id),fr.hfr_fn',mk_inst id ASSIGN [Var v] [fr.hfr_runner],pt.fdp_target) ==>
  fmp_dyn_visit fr D pt
    (([],d,id),fr.hfr_fn',mk_inst id ASSIGN [Var v] [fr.hfr_runner],pt.fdp_target)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_dyn_block_point _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def, fmp_handoff_point_def]) >>
  `get_instruction bb pt.fdp_target.vs_inst_idx = SOME (mk_inst id ASSIGN [Var v] [fr.hfr_runner])` by
    (qpat_x_assum `fmp_dyn_visit fr D other _` mp_tac >>
     simp[fmp_dyn_visit_def] >> metis_tac[optionTheory.SOME_11]) >>
  `TAKE 1 (DROP pt.fdp_target.vs_inst_idx bb.bb_instructions) =
    [mk_inst id ASSIGN [Var v] [fr.hfr_runner]]` by
    gvs[get_instruction_def, TAKE1_DROP] >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  simp[fmp_dyn_visit_def] >>
  disj2_tac >> disj1_tac >>
  qexists_tac `[mk_inst id ASSIGN [Var v] [fr.hfr_runner]]` >>
  simp[fmp_dyn_expansion_def, mk_inst_def, fmp_target_run_def, run_insts_def,
       venom_state_component_equality, get_instruction_def, AllCaseEqs()] >>
  gvs[get_instruction_def, TAKE1_DROP] >>
  qexists_tac `pt.fdp_target` >> simp[]
QED

Triviality fmp_dyn_map_through_terminator_restore:
  fmp_dyn_block_point fr D bb pt /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  ~MEM fr.hfr_runner (fn_ir_vars fr.hfr_fn) /\
  (restores = [] \/ ?id v. restores =
    [(([],d,id),fr.hfr_fn',mk_inst id ASSIGN [Var v] [fr.hfr_runner],pt.fdp_target)]) /\
  EVERY (\visit. ?point. fmp_dyn_visit fr D point visit) restores /\
  DROP k vs = restores ++ (([],d,jump.fdp_inst.inst_id),fr.hfr_fn',jump.fdp_inst,jump.fdp_target)::rest /\
  a = k + LENGTH restores /\ a < LENGTH vs /\
  EL a vs = (([],d,jump.fdp_inst.inst_id),fr.hfr_fn',jump.fdp_inst,jump.fdp_target) /\
  jump.fdp_sites SUBMAP pt.fdp_sites /\ jump.fdp_prov = pt.fdp_prov /\
  jump.fdp_source = pt.fdp_source /\
  jump.fdp_target.vs_inst_idx = pt.fdp_target.vs_inst_idx + LENGTH restores /\
  jump.fdp_target.vs_current_bb = pt.fdp_target.vs_current_bb /\
  fmp_dyn_visit fr D jump (EL a vs) /\
  fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs k) rmap ==>
  fmp_dyn_generation_map fr jump (o2DynRootsDefs$roots_at vs a) rmap /\
  (o2DynRootsDefs$roots_at vs a).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
  (fmp_dyn_mapped_suffix fr D vs a jump rmap ==> fmp_dyn_mapped_suffix fr D vs k pt rmap)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `fmp_handoff_frame_pre fr jump.fdp_restored D jump.fdp_prefix jump.fdp_sites
    jump.fdp_lo jump.fdp_floor jump.fdp_prov jump.fdp_taint jump.fdp_inst
    (fmp_handoff_align jump.fdp_source jump.fdp_target) jump.fdp_target` by
    (qpat_assum `EL a vs = _` (fn eq =>
       qpat_assum `fmp_dyn_visit fr D jump (EL a vs)`
         (mp_tac o REWRITE_RULE [eq, fmp_dyn_visit_def])) >> simp[]) >>
  qpat_x_assum `restores = [] \/ _` strip_assume_tac
  >- (`a = k` by simp[] >> qpat_x_assum `a = k` SUBST_ALL_TAC >> simp[] >>
      mp_tac (Q.INST [`R` |-> `o2DynRootsDefs$roots_at vs k`,
        `R'` |-> `o2DynRootsDefs$roots_at vs k`, `next` |-> `jump`]
        fmp_dyn_same_provenance_restrict) >>
      simp[fmp_dyn_live_def, fmp_dyn_mapped_suffix_def, fmp_dyn_live_generation_def]) >>
  `a = SUC k` by simp[ADD1] >> qpat_x_assum `a = SUC k` SUBST_ALL_TAC >>
  qabbrev_tac `restore = mk_inst id ASSIGN [Var v] [fr.hfr_runner]` >>
  `EL k vs = (([],d,id),fr.hfr_fn',restore,pt.fdp_target)` by
    (qpat_assum `DROP k vs = _` (mp_tac o Q.AP_TERM `HD`) >>
     simp[HD_DROP, Abbr `restore`]) >>
  `fmp_dyn_visit fr D pt (EL k vs)` by
    (simp[Abbr `restore`] >> irule fmp_dyn_restore_visit_at_point >> simp[] >>
     qpat_x_assum `EVERY _ restores` mp_tac >> simp[] >> metis_tac[]) >>
  `(o2DynRootsDefs$roots_at vs (SUC k)).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites /\
   !v. MEM v (fn_ir_vars fr.hfr_fn) ==>
     FLOOKUP (o2DynRootsDefs$roots_at vs (SUC k)).re_vars v =
     FLOOKUP (o2DynRootsDefs$roots_at vs k).re_vars v` by
    (mp_tac (Q.INST [`pt` |-> `pt`, `next` |-> `jump`, `k` |-> `k`]
       fmp_dyn_map_after_fresh_prefix) >>
     simp[Abbr `restore`, mk_inst_def, o2DynRootsDefsTheory.dyn_alloc_site_def] >>
     decide_tac) >>
  `!g. fmp_dyn_live_generation fr jump (o2DynRootsDefs$roots_at vs (SUC k)) g <=>
       fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) g` by
    simp[fmp_dyn_live_generations_cong] >>
  `fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs (SUC k)) rmap` by
    metis_tac[fmp_dyn_generation_map_fresh] >>
  conj_tac
  >- (mp_tac (Q.INST [`R` |-> `o2DynRootsDefs$roots_at vs (SUC k)`,
        `R'` |-> `o2DynRootsDefs$roots_at vs (SUC k)`, `next` |-> `jump`]
        fmp_dyn_same_provenance_restrict) >> simp[fmp_dyn_live_def]) >>
  simp[] >> strip_tac >>
  irule (Q.INST [`a` |-> `k`] fmp_dyn_mapped_suffix_fresh) >>
  simp[Abbr `restore`, mk_inst_def, mem_read_ops_def, mem_write_ops_def] >>
  qexists_tac `jump` >> PURE_REWRITE_TAC [GSYM ADD1] >> simp[]
QED

Triviality fmp_dyn_jump_roots:
  SUC a < LENGTH vs /\
  EL a vs = (ev,fn,inst,s) /\ EL (SUC a) vs = (ev',fn,inst',tphi) /\
  inst_wf inst /\ MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
  enters_block fn w tphi ==>
  o2DynRootsDefs$roots_at vs (SUC a) =
    o2DynRootsDefs$entry_roots fn tphi (o2DynRootsDefs$roots_at vs a) /\
  (o2DynRootsDefs$roots_at vs (SUC a)).re_sites = (o2DynRootsDefs$roots_at vs a).re_sites
Proof
  strip_tac >>
  `o2DynRootsDefs$visit_roots (o2DynRootsDefs$roots_at vs a) (ev',fn,inst',tphi) =
   o2DynRootsDefs$entry_roots fn tphi (o2DynRootsDefs$roots_at vs a)` by
    metis_tac[fmp_dyn_entered_visit_roots] >>
  simp[fmp_dyn_roots_at_suc, fmp_dyn_jump_gen_step] >>
  simp[o2DynRootsDefsTheory.entry_roots_def] >> CASE_TAC >> simp[]
QED

Theorem fmp_dyn_block_map_terminator:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn \/
   LENGTH (fn_user_param_insts fr.hfr_fn) <= LENGTH fr.hfr_params) /\
  fmp_dyn_block_map_input fr D bb d fuel vs rest k pt rmap /\
  ~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source /\
  ~in_revert_forward fr.hfr_fn pt.fdp_source /\
  is_terminator pt.fdp_inst.inst_opcode /\
  (!w. rest <> [] /\ exec_block fuel fr.hfr_target bb pt.fdp_target = OK w /\ ~w.vs_halted ==>
    ?tphi ev inst. enters_block fr.hfr_fn' w tphi /\ HD rest = (ev,fr.hfr_fn',inst,tphi)) /\
  (!j w tphi bb1 next mapp.
    rest <> [] /\ exec_block fuel fr.hfr_target bb pt.fdp_target = OK w /\ ~w.vs_halted /\
    DROP j vs = rest /\ enters_block fr.hfr_fn' w tphi /\
    lookup_block tphi.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb1 /\
    fmp_dyn_block_point fr D bb1 next /\
    (tphi = next.fdp_target \/
     ?id bound. get_instruction bb1 tphi.vs_inst_idx =
       SOME (mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]) /\
       !k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name tphi 1 next.fdp_target) /\
    fmp_dyn_generation_map fr next (o2DynRootsDefs$roots_at vs j) mapp /\
    FDOM mapp = FDOM (o2DynRootsDefs$roots_at vs j).re_sites ==>
    fmp_dyn_mapped_suffix fr D vs j next mapp) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_dyn_block_map_input _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_dyn_block_map_input_def]) >>
  qpat_assum `fmp_dyn_block_point _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def]) >>
  drule_all fmp_dyn_block_terminator_layout >>
  disch_then (qspecl_then [`fuel`, `d`] (qx_choosel_then [`restores`, `jump`]
    (map_every assume_tac o CONJUNCTS))) >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  qabbrev_tac `term_idx = k + LENGTH restores` >>
  `term_idx < LENGTH vs /\ DROP (SUC term_idx) vs = rest /\
   EL term_idx vs = (([],d,pt.fdp_inst.inst_id),fr.hfr_fn',pt.fdp_inst,jump.fdp_target)` by
    (`DROP k vs = (restores ++ [(([],d,pt.fdp_inst.inst_id),fr.hfr_fn',pt.fdp_inst,jump.fdp_target)]) ++ rest` by
       (PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
     drule_all fmp_dyn_trace_prefix_indices >>
     DISCH_THEN (CONJUNCTS_THEN2 kall_tac (CONJUNCTS_THEN2 assume_tac
       (qspec_then `LENGTH restores` assume_tac))) >>
     conj_tac >- (qpat_assum `_ < LENGTH _ ==> _` mp_tac >> simp[Abbr `term_idx`]) >>
     conj_tac
     >- (`SUC term_idx = k + LENGTH (restores ++ [(([],d,pt.fdp_inst.inst_id),
           fr.hfr_fn',pt.fdp_inst,jump.fdp_target)])` by (simp[Abbr `term_idx`] >> decide_tac) >>
         asm_rewrite_tac []) >>
     qpat_assum `_ < LENGTH _ ==> _` mp_tac >> simp[EL_APPEND2, Abbr `term_idx`]) >>
  `fmp_handoff_frame_pre fr jump.fdp_restored D jump.fdp_prefix jump.fdp_sites
    jump.fdp_lo jump.fdp_floor jump.fdp_prov jump.fdp_taint jump.fdp_inst
    (fmp_handoff_align jump.fdp_source jump.fdp_target) jump.fdp_target` by
    (qpat_assum `fmp_dyn_visit fr D jump _` (mp_tac o REWRITE_RULE [fmp_dyn_visit_def]) >> simp[]) >>
  `~MEM fr.hfr_runner (fn_ir_vars fr.hfr_fn) /\ inst_wf pt.fdp_inst` by
    (drule fmp_handoff_pre_reachable >> strip_tac >>
     drule_all fmp_stretch_source_sites_static >> strip_tac >>
     conj_tac
     >- (qpat_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
           (mp_tac o SIMP_RULE (srw_ss()) [fmp_focus_rel_at_def, fmp_frame_rel_at_def, LET_THM]) >>
         metis_tac[fmp_stage_runner_fresh]) >>
     fs[active_inst_def, fn_inst_wf_def] >> metis_tac[MEM_EL]) >>
  mp_tac (Q.INST [`a` |-> `term_idx`, `fr` |-> `fr`, `D` |-> `D`, `bb` |-> `bb`,
    `pt` |-> `pt`, `jump` |-> `jump`, `d` |-> `d`, `k` |-> `k`, `vs` |-> `vs`,
    `rest` |-> `rest`, `restores` |-> `restores`, `rmap` |-> `rmap`]
    fmp_dyn_map_through_terminator_restore) >>
  impl_tac >- simp[Abbr `term_idx`] >> strip_tac >>
  qpat_assum `fmp_dyn_mapped_suffix fr D vs term_idx jump rmap ==> _` irule >>
  `jump.fdp_inst.inst_opcode <> BUMP` by
    (strip_tac >> metis_tac[is_terminator_def]) >>
  Cases_on `rest = []`
  >- (`LENGTH vs <= SUC term_idx` by
        (qpat_assum `DROP (SUC term_idx) vs = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[]) >>
      irule (Q.INST [`next` |-> `jump`, `ev` |-> `([],d,pt.fdp_inst.inst_id)`]
        fmp_dyn_mapped_suffix_kept) >>
      simp[fmp_dyn_mapped_suffix_end, o2FmpLoweringHandoffDefsTheory.gen_demanded_def] >>
      qexists_tac `jump` >> rpt strip_tac >> decide_tac) >>
  `SUC term_idx < LENGTH vs` by
    (`0 < LENGTH rest` by (Cases_on `rest` >> fs[]) >>
     qpat_assum `DROP (SUC term_idx) vs = _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[] >> decide_tac) >>
  qpat_assum `rest <> [] ==> ?w. _` (fn th =>
    qpat_assum `rest <> []` (qx_choose_then `w` strip_assume_tac o MATCH_MP th)) >>
  qpat_x_assum `!w. _ ==> ?tphi ev inst. _` (qspec_then `w` mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`tphi`, `ev'`, `inst'`] strip_assume_tac) >>
  `EL (SUC term_idx) vs = (ev',fr.hfr_fn',inst',tphi)` by
    (qpat_assum `DROP (SUC term_idx) vs = rest` (mp_tac o Q.AP_TERM `HD`) >> simp[HD_DROP]) >>
  qpat_x_assum `!w tphi. _ ==> ?lbl bb next. _` (qspecl_then [`w`,`tphi`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`lbl`, `bb1`, `next`] (map_every assume_tac o CONJUNCTS)) >>
  drule_all fmp_dyn_jump_roots >> strip_tac >>
  qpat_assum `fmp_dyn_block_point fr D bb1 next`
    (strip_assume_tac o REWRITE_RULE [fmp_dyn_block_point_def, fmp_handoff_point_def]) >>
  qabbrev_tac `aligned = next with fdp_source :=
    next.fdp_source with vs_gas_readings := jump.fdp_target.vs_gas_readings` >>
  `enters_block fr.hfr_fn (jump_to lbl (fmp_handoff_align jump.fdp_source jump.fdp_target))
       aligned.fdp_source` by
    (mp_tac (Q.INST [`ws` |-> `jump.fdp_target.vs_gas_readings`]
       (MATCH_MP enters_block_gas_update
         (ASSUME ``enters_block fr.hfr_fn (jump_to lbl pt.fdp_source) next.fdp_source``))) >>
     simp[Abbr `aligned`,fmp_handoff_align_def,jump_to_def]) >>
  `fmp_handoff_align aligned.fdp_source aligned.fdp_target =
    fmp_handoff_align next.fdp_source next.fdp_target` by
    simp[Abbr `aligned`,fmp_handoff_align_def] >>
  `next.fdp_prov = entry_prov fr.hfr_fn
     (jump_to lbl (fmp_handoff_align jump.fdp_source jump.fdp_target)) jump.fdp_prov` by
    (mp_tac (ASSUME ``next.fdp_prov = entry_prov fr.hfr_fn (jump_to lbl pt.fdp_source) pt.fdp_prov``) >>
     simp[entry_prov_def,fmp_handoff_align_def,jump_to_def]) >>
  `fmp_dyn_generation_map fr next (o2DynRootsDefs$roots_at vs (SUC term_idx)) rmap /\
   !gen. fmp_dyn_live_generation fr next (o2DynRootsDefs$roots_at vs (SUC term_idx)) gen ==>
         fmp_dyn_live_generation fr jump (o2DynRootsDefs$roots_at vs term_idx) gen` by
    (mp_tac (Q.INST [`k` |-> `0`, `pt` |-> `jump`, `next` |-> `aligned`, `tphi` |-> `tphi`, `lbl` |-> `lbl`,
      `a` |-> `fmp_handoff_align jump.fdp_source jump.fdp_target`,
      `R` |-> `o2DynRootsDefs$roots_at vs term_idx`, `R'` |-> `o2DynRootsDefs$roots_at vs (SUC term_idx)`]
      fmp_dyn_generation_map_jump) >>
     impl_tac >-
       (map_every (fn pat => qpat_assum pat mp_tac)
          [`Abbrev (aligned = _)`,
           `jump.fdp_restored`, `~next.fdp_restored`,
           `jump.fdp_source = pt.fdp_source`, `jump.fdp_inst = pt.fdp_inst`,
           `next.fdp_sites = jump.fdp_sites`, `w = jump_to lbl jump.fdp_target`,
           `fmp_handoff_frame_pre fr jump.fdp_restored D _ _ _ _ _ _ _ _ _`,
           `fmp_handoff_frame_pre fr F D next.fdp_prefix _ _ _ _ _ _ _ _`,
           `MEM pt.fdp_inst.inst_opcode [JMP; JNZ; DJMP]`,
           `step_inst 0 fr.hfr_source pt.fdp_inst _ = OK _`,
           `enters_block fr.hfr_fn _ aligned.fdp_source`,
           `enters_block fr.hfr_fn' w tphi`,
           `fmp_handoff_align aligned.fdp_source aligned.fdp_target = _`,
           `next.fdp_prov = entry_prov fr.hfr_fn
              (jump_to lbl (fmp_handoff_align jump.fdp_source jump.fdp_target)) jump.fdp_prov`,
           `fmp_dyn_generation_map fr jump (o2DynRootsDefs$roots_at vs term_idx) rmap`,
           `o2DynRootsDefs$roots_at vs (SUC term_idx) = entry_roots fr.hfr_fn' tphi _`] >>
        POP_ASSUM_LIST (K ALL_TAC) >> rpt DISCH_TAC >>
        gvs[Abbr `aligned`, SUBMAP_REFL]) >>
     simp[fmp_dyn_generation_map_def,fmp_dyn_live_generation_def,fmp_dyn_live_def,Abbr `aligned`] >>
     strip_tac >> simp[]) >>
  `fmp_dyn_mapped_suffix fr D vs (SUC term_idx) next rmap` by
    (qpat_assum `!j w tphi bb1 next mapp. _`
       (qspecl_then [`SUC term_idx`,`w`,`tphi`,`bb1`,`next`,`rmap`] mp_tac) >> simp[]) >>
  irule (Q.INST [`next` |-> `next`, `ev` |-> `([],d,pt.fdp_inst.inst_id)`]
    fmp_dyn_mapped_suffix_kept) >> simp[] >> metis_tac[]
QED
