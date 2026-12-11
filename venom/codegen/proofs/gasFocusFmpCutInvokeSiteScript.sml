(* Identify the two sides of the restored INVOKE before installing the
   callee frame. The saved heads are the actual caller states. *)
Theory gasFocusFmpCutInvokeSite
Ancestors
  gasFocusFmpStagePin fmpStageFmpStepsInvokePosition fmpStageRel
  o1PassContract contextCodegenRel venomExecSemantics venomExecProps
  lowerDloadPtrRawReachable unitShapeDefs
  venomInst venomState venomWf ptrDiscipline finite_map pred_set list

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_stage_rel_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 (qx_choose_then `fn'` strip_assume_tac) strip_assume_tac)) >>
  conj_tac
  >- (simp[fmp_saved_rel_def] >> qexists `fn'` >> simp[]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
   ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM, o1_fn_shape_def, wf_function_def, fn_labels_def]) >>
  `pre_fmp_syntax_ok callee` by
    (fs[o1_pre_def, EVERY_MEM, o1_fn_row_def] >> metis_tac[lookup_function_MEM]) >>
  drule_all focus_fmp_selected_root_pin >>
  disch_then (qx_choose_then `callee'` (qx_choose_then `ci`
    (qx_choose_then `cc` (qx_choose_then `cr` strip_assume_tac)))) >>
  drule_all fmp_frame_invoke_position >>
  disch_then (qx_choose_then `j` strip_assume_tac) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (fs[active_inst_def] >> metis_tac[MEM_lookup_block]) >>
  `?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
         t.vs_inst_idx < LENGTH bb'.bb_instructions /\
         EL t.vs_inst_idx bb'.bb_instructions = j` by
    (fs[active_inst_def] >> metis_tac[MEM_lookup_block]) >>
  qhdtm_x_assum `fmp_frame_rel` mp_tac >>
  simp[fmp_frame_rel_def] >>
  disch_then (qx_choose_then `infos` (qx_choose_then `ctx`
    (qx_choose_then `runner` strip_assume_tac))) >>
  (metis_tac[])
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 1998931 proof
Proof
  strip_tac >>
  fs[fmp_stage_rel_def] >>
  conj_tac >- (simp[fmp_saved_rel_def] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM, o1_fn_shape_def, wf_function_def]) >>
  `pre_fmp_ops callee` by
    (fs[o1_pre_def, EVERY_MEM, o1_fn_row_def] >> metis_tac[lookup_function_MEM]) >>
  mp_tac (Q.INST [`C` |-> `C3`, `C'` |-> `C4`, `fn` |-> `callee`,
                  `name` |-> `nm`] focus_fmp_selected_root_pin) >>
  simp[] >>
  disch_then (qx_choosel_then [`callee'`, `ci`, `cc`, `cr`] strip_assume_tac) >>
  drule_all active_inst_block_lookup >>
  simp[get_instruction_def, AllCaseEqs()] >> strip_tac >>
  qhdtm_x_assum `fmp_frame_rel` mp_tac >>
  simp[fmp_frame_rel_def] >>
  disch_then (qx_choosel_then [`infos`, `ctx`, `runner`] strip_assume_tac) >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by metis_tac[] >>
  drule_all fmp_stage_invoke_at >> strip_tac >>
  drule_all (Q.INST [`plan` |-> `fmp_stage_plan infos ctx fn`] fmp_invoke_root_offset) >>
  strip_tac >>
  `j = t.vs_inst_idx` by (fs[] >> decide_tac) >>
  qpat_x_assum `j = t.vs_inst_idx` SUBST_ALL_TAC >>
  `MEM bb' fn'.fn_blocks /\ bb'.bb_label = t.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `active_inst fn' (EL t.vs_inst_idx bb'.bb_instructions) t /\
   MEM (EL t.vs_inst_idx bb'.bb_instructions) (fn_insts fn')` by
    (conj_tac
     >- (pure_rewrite_tac[active_inst_def] >> qexists_tac `bb'` >>
         rpt (CONJ_TAC >- first_assum ACCEPT_TAC) >> REFL_TAC) >>
     pure_rewrite_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists_tac `bb'` >> conj_tac >- first_assum ACCEPT_TAC >>
     irule EL_MEM >> first_assum ACCEPT_TAC) >>
  `(EL t.vs_inst_idx bb'.bb_instructions).inst_opcode = INVOKE /\
   (EL t.vs_inst_idx bb'.bb_instructions).inst_id = ivk.inst_id` by
    (Cases_on `EL t.vs_inst_idx bb'.bb_instructions = ivk` >- simp[] >>
     TRY (qpat_assum `EL t.vs_inst_idx bb'.bb_instructions = _`
       (fn eq => qpat_assum `EL s.vs_inst_idx bb.bb_instructions = ivk`
         (fn src => qpat_assum `EL t.vs_inst_idx bb'.bb_instructions <> ivk`
           (mp_tac o REWRITE_RULE [eq,src]))) >> simp[] >> NO_TAC) >>
     drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[]) >>
  qexistsl_tac [`bb'`, `infos`, `ctx`, `runner`, `ci`, `cc`, `cr`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  metis_tac[]
QED
*)
Theorem focus_fmp_cut_invoke_saved_site:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C3 C4 /\
  o1_ctx_shape C3 /\ o1_ctx_shape C4 /\ o1_pre 3 C3 C4 /\
  lookup_function fn.fn_name C3.ctx_functions = SOME fn /\
  lookup_function nm C3.ctx_functions = SOME callee /\
  callee.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok callee /\
  active_inst fn ivk s /\ ivk.inst_opcode = INVOKE /\
  decode_invoke ivk = SOME (nm,ops) /\
  fmp_stage_rel D C4 sm fmp0 raw0 eom T stk PG G tn fn s lo t ts ==>
  fmp_saved_rel C4 sm fmp0 raw0
    (<|cf_fn := fn; cf_inst := ivk; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk) ((t,lo)::ts) /\
  ?fn' bb bb' j infos ctx runner callee' ci cc cr.
    lookup_function fn.fn_name C4.ctx_functions = SOME fn' /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    fmp_stage_lowered infos ctx runner fn fn' /\
    t.vs_current_bb = s.vs_current_bb /\
    t.vs_inst_idx =
      fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn s.vs_current_bb)
        s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
      (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
       then 1 else 0) /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    t.vs_inst_idx < LENGTH bb'.bb_instructions /\
    EL t.vs_inst_idx bb'.bb_instructions = j /\
    active_inst fn' j t /\ MEM j (fn_insts fn') /\
    j.inst_opcode = INVOKE /\ j.inst_id = ivk.inst_id /\
    lookup_function nm C4.ctx_functions = SOME callee' /\
    fn_entry_label callee' = fn_entry_label callee /\
    fmp_stage_lowered ci cc cr callee callee' /\
    (fn_is_context_entry cc callee <=> C3.ctx_entry = SOME nm)
Proof
  strip_tac >>
  fs[fmp_stage_rel_def] >>
  conj_tac >- (simp[fmp_saved_rel_def] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM, o1_fn_shape_def, wf_function_def]) >>
  `pre_fmp_syntax_ok callee` by
    (fs[o1_pre_def, EVERY_MEM, o1_fn_row_def] >> metis_tac[lookup_function_MEM]) >>
  mp_tac (Q.INST [`C` |-> `C3`, `C'` |-> `C4`, `fn` |-> `callee`,
                  `name` |-> `nm`] focus_fmp_selected_root_pin) >>
  simp[] >>
  disch_then (qx_choosel_then [`callee'`, `ci`, `cc`, `cr`] strip_assume_tac) >>
  drule_all active_inst_block_lookup >>
  simp[get_instruction_def, AllCaseEqs()] >> strip_tac >>
  qhdtm_x_assum `fmp_frame_rel` mp_tac >>
  simp[fmp_frame_rel_def] >>
  disch_then (qx_choosel_then [`infos`, `ctx`, `runner`] strip_assume_tac) >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by metis_tac[] >>
  drule_all fmp_stage_invoke_at >> strip_tac >>
  drule_all (Q.INST [`plan` |-> `fmp_stage_plan infos ctx fn`] fmp_invoke_root_offset) >>
  strip_tac >>
  `j = t.vs_inst_idx` by (fs[] >> decide_tac) >>
  qpat_x_assum `j = t.vs_inst_idx` SUBST_ALL_TAC >>
  `MEM bb' fn'.fn_blocks /\ bb'.bb_label = t.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `active_inst fn' (EL t.vs_inst_idx bb'.bb_instructions) t /\
   MEM (EL t.vs_inst_idx bb'.bb_instructions) (fn_insts fn')` by
    (conj_tac
     >- (pure_rewrite_tac[active_inst_def] >> qexists_tac `bb'` >>
         rpt (CONJ_TAC >- first_assum ACCEPT_TAC) >> REFL_TAC) >>
     pure_rewrite_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists_tac `bb'` >> conj_tac >- first_assum ACCEPT_TAC >>
     irule EL_MEM >> first_assum ACCEPT_TAC) >>
  `(EL t.vs_inst_idx bb'.bb_instructions).inst_opcode = INVOKE /\
   (EL t.vs_inst_idx bb'.bb_instructions).inst_id = ivk.inst_id` by
    (Cases_on `EL t.vs_inst_idx bb'.bb_instructions = ivk` >- simp[] >>
     TRY (qpat_assum `EL t.vs_inst_idx bb'.bb_instructions = _`
       (fn eq => qpat_assum `EL s.vs_inst_idx bb.bb_instructions = ivk`
         (fn src => qpat_assum `EL t.vs_inst_idx bb'.bb_instructions <> ivk`
           (mp_tac o REWRITE_RULE [eq,src]))) >> simp[] >> NO_TAC) >>
     drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[]) >>
  qexistsl_tac [`bb'`, `infos`, `ctx`, `runner`, `ci`, `cc`, `cr`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  metis_tac[]
QED
