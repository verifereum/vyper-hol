(* Memory at an aligned, actually fetched FmpLowering instruction. *)
Theory gasFocusFmpCutPointMemory
Ancestors
  gasFocusFmpCutKeptRanges gasFocusFmpCutForwardLayout fmpStageCoverInv contextActiveInstProps
  fmpStageCoverMem fmpStageCoverMemAssemble fmpStageFmpStepsInvokePosition fmpStageControl
  fmpStageOpCode fmpLowerDefs fmpStepLayout
  fmpStageRel lowerDloadPtrRawReachable o1PassContract ptrDiscipline contextCodegenRel
  unitMemInv codegenRel venomExecSemantics venomInst venomWf finite_map list

Theorem cut_point_quiet[local]:
  fmp_inserted_op ti.inst_opcode \/ MEM ti.inst_opcode [INVOKE; PHI] ==>
  lowered_mem_fact eom C4 fn' ti t
Proof
  rw[fmp_inserted_op_def, lowered_mem_fact_def, lowered_mem_ok_def] >>
  simp[inst_mem_ranges_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def]
QED

Theorem cut_point_forward[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ o1_ctx_shape C' /\ o1_fn_row 3 fn /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fn.fn_fmp_signature = NONE /\ fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  t.vs_current_bb = s.vs_current_bb /\
  t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
    (if restored /\
        (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
     then 1 else 0) /\ in_revert_forward fn s ==>
  in_revert_forward fn' t
Proof
  strip_tac >>
  `?p j. revert_forward_pair bb p j /\ (s.vs_inst_idx = p \/ s.vs_inst_idx = j)` by
    (gvs[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
  drule_all (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV)
    focus_fmp_cut_forward_layout) >> simp[] >> strip_tac >>
  `p <= j` by (fs[revert_forward_pair_def] >> decide_tac) >>
  `s.vs_inst_idx - p <= j-p /\ (s.vs_inst_idx-p) + p = s.vs_inst_idx` by decide_tac >>
  qpat_x_assum `!h. h <= j-p ==> _` (qspec_then `s.vs_inst_idx-p` mp_tac) >>
  simp[] >> strip_tac >>
  gvs[in_revert_forward_def, revert_forward_at_def, arithmeticTheory.ADD_COMM] >> metis_tac[]
QED

(* Proof before the SETFMP redraft - scratch break count, job 2001736 proof (focus_fmp_cut_fetched_opcode)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by metis_tac[active_inst_block_lookup] >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ inst = EL s.vs_inst_idx bb.bb_instructions` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  qabbrev_tac `q = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions s.vs_inst_idx` >>
  qabbrev_tac `d:num = if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
                   then 1 else 0` >>
  Cases_on `t.vs_inst_idx <> q+d \/ MEM inst.inst_opcode [DALLOCA; RETPC_PARAM]`
  >- (disj1_tac >>
      qabbrev_tac `lbl = s.vs_current_bb` >>
      qabbrev_tac `root = if fn_is_context_entry ctx fn /\
                            IS_SOME (fmp_stage_root infos ctx fn) then
           (case fmp_entry_root_blocks infos fn of
              NONE => NONE
            | SOME labels =>
                if MEM lbl labels then
                  SOME (lbl,
                    if fn_entry_label fn = SOME lbl then
                      LENGTH (FILTER (\i. is_param_opcode i.inst_opcode)
                                     bb.bb_instructions)
                    else phi_prefix_length bb.bb_instructions)
                else NONE)
           else fmp_stage_root infos ctx fn` >>
      `!n. fmp_stage_tidx (fmp_stage_plan infos ctx fn) root
                  lbl bb.bb_instructions n =
            fmp_stage_tidx (fmp_stage_plan infos ctx fn)
                  (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions n` by
        (gen_tac >> Cases_on `fn_is_context_entry ctx fn`
         >- (drule_all fmp_control_source_root >>
             disch_then (qspec_then `infos` assume_tac) >>
             Cases_on `fn.fn_fmp_signature` >>
             Cases_on `FLOOKUP infos fn.fn_name` >>
             Cases_on `split_fmp_entry fn` >>
             Cases_on `fn.fn_blocks` >>
             gvs[Abbr `root`, fmp_stage_root_def, AllCaseEqs(), lookup_block_def, FIND_thm] >>
             rename1 `split_fmp_entry fn = SOME layout` >> Cases_on `layout` >>
             gvs[AllCaseEqs(), FIND_thm] >>
             Cases_on `fmp_entry_root_blocks infos fn` >> gvs[] >>
             rename1 `FLOOKUP infos fn.fn_name = SOME info` >>
             Cases_on `info.fi_needs_fmp` >> gvs[]) >>
         Cases_on `fmp_stage_root infos ctx fn` >>
         gvs[Abbr `root`, fmp_stage_tidx_def, fmp_stage_root_at_def,
             fmp_stage_roots_def, alistTheory.ALOOKUP_def, pairTheory.FORALL_PROD] >>
         rename1 `fmp_stage_root _ _ _ = SOME rp` >> PairCases_on `rp` >>
         Cases_on `t.vs_current_bb = rp0` >>
         gvs[alistTheory.ALOOKUP_def] >>
         `rp0 <> t.vs_current_bb` by metis_tac[] >> simp[]) >>
      `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
           t.vs_inst_idx < LENGTH b.bb_instructions /\
           fmp_inserted_op (EL t.vs_inst_idx b.bb_instructions).inst_opcode` by
        (irule fmp_cover_inserted_from_root_structural >>
         simp[fmp_inserted_op_def] >>
         qexistsl_tac [`bb`, `ctx`, `fn`, `s.vs_inst_idx`, `infos`, `runner`] >>
         qpat_assum `Abbrev (root = _)` (fn th => PURE_REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
         `q + d < fmp_stage_tidx (fmp_stage_plan infos ctx fn)
            (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions (SUC s.vs_inst_idx)` by
           simp[Abbr `q`, Abbr `d`, fmp_cov_tidx_lt] >>
         Cases_on `restored` >>
         Cases_on `(lbl,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)` >>
         gvs[fmp_inserted_op_def, Abbr `d`, Abbr `q`] >> rw[] >> gvs[]) >>
      gvs[get_instruction_def]) >>
  `pre_fmp_opcode inst.inst_opcode` by
    (fs[pre_fmp_ops_def, EVERY_MEM] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by gvs[] >>
      drule_all fmp_stage_invoke_at >>
      disch_then (qx_choose_then `b` (qx_choose_then `j`
        (MAP_EVERY assume_tac o CONJUNCTS))) >>
      drule_all (Q.INST [`plan` |-> `fmp_stage_plan infos ctx fn`] fmp_invoke_root_offset) >>
      strip_tac >>
      `j = t.vs_inst_idx` by (fs[Abbr `q`, Abbr `d`]) >>
      `ti = EL j b.bb_instructions` by gvs[get_instruction_def] >>
      `(EL j b.bb_instructions).inst_opcode = INVOKE` by
        (qpat_x_assum `(_ /\ _) \/ (?sp sp'. _)` strip_assume_tac
         >- gvs[] >>
         drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[]) >>
      gvs[]) >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> DALLOCA /\
   (EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> INVOKE /\
   (EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> RETPC_PARAM /\
   pre_fmp_opcode (EL s.vs_inst_idx bb.bb_instructions).inst_opcode` by gvs[] >>
  drule_all fmp_stage_kept_inst_at >> strip_tac >>
  gvs[get_instruction_def, Abbr `q`, Abbr `d`]
QED
*)
Theorem focus_fmp_cut_fetched_opcode:
  wf_function fn /\ ALL_DISTINCT (fn_labels fn') /\ pre_fmp_syntax_ok fn /\
  active_inst fn inst s /\ active_inst fn' ti t /\
  fmp_stage_rel D C4 sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C4.ctx_functions = SOME fn' ==>
  (inst.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn) \/
  fmp_inserted_op ti.inst_opcode \/
  (inst.inst_opcode = INVOKE /\ ti.inst_opcode = INVOKE) \/ (~MEM inst.inst_opcode [DALLOCA; RETPC_PARAM] /\ ti = inst)
Proof
  strip_tac >> Cases_on `inst.inst_opcode = SETFMP`
  >- simp[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def] >>
  disj2_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by metis_tac[active_inst_block_lookup] >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ inst = EL s.vs_inst_idx bb.bb_instructions` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  qabbrev_tac `q = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions s.vs_inst_idx` >>
  qabbrev_tac `d:num = if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
                   then 1 else 0` >>
  Cases_on `t.vs_inst_idx <> q+d \/ MEM inst.inst_opcode [DALLOCA; RETPC_PARAM]`
  >- (disj1_tac >>
      qabbrev_tac `lbl = s.vs_current_bb` >>
      qabbrev_tac `root = if fn_is_context_entry ctx fn /\
                            IS_SOME (fmp_stage_root infos ctx fn) then
           (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
              NONE => NONE
            | SOME labels =>
                if MEM lbl labels then
                  SOME (lbl,
                    if fn_entry_label fn = SOME lbl then
                      LENGTH (FILTER (\i. is_param_opcode i.inst_opcode)
                                     bb.bb_instructions)
                    else phi_prefix_length bb.bb_instructions)
                else NONE)
           else fmp_stage_root infos ctx fn` >>
      `!n. fmp_stage_tidx (fmp_stage_plan infos ctx fn) root
                  lbl bb.bb_instructions n =
            fmp_stage_tidx (fmp_stage_plan infos ctx fn)
                  (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions n` by
        (gen_tac >> Cases_on `fn_is_context_entry ctx fn`
         >- (drule_all fmp_control_source_root >>
             disch_then (qspec_then `infos` assume_tac) >>
             Cases_on `fn.fn_fmp_signature` >>
             Cases_on `FLOOKUP infos fn.fn_name` >>
             Cases_on `split_fmp_entry fn` >>
             Cases_on `fn.fn_blocks` >>
             gvs[Abbr `root`, fmp_stage_root_def, AllCaseEqs(), lookup_block_def, FIND_thm] >>
             rename1 `split_fmp_entry fn = SOME layout` >> Cases_on `layout` >>
             gvs[AllCaseEqs(), FIND_thm] >>
             Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >> gvs[] >>
             rename1 `FLOOKUP infos fn.fn_name = SOME info` >>
             Cases_on `info.fi_needs_fmp` >> gvs[]) >>
         Cases_on `fmp_stage_root infos ctx fn` >>
         gvs[Abbr `root`, fmp_stage_tidx_def, fmp_stage_root_at_def,
             fmp_stage_roots_def, alistTheory.ALOOKUP_def, pairTheory.FORALL_PROD] >>
         rename1 `fmp_stage_root _ _ _ = SOME rp` >> PairCases_on `rp` >>
         Cases_on `t.vs_current_bb = rp0` >>
         gvs[alistTheory.ALOOKUP_def] >>
         `rp0 <> t.vs_current_bb` by metis_tac[] >> simp[]) >>
      `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
           t.vs_inst_idx < LENGTH b.bb_instructions /\
           fmp_inserted_op (EL t.vs_inst_idx b.bb_instructions).inst_opcode` by
        (irule fmp_cover_inserted_from_root_structural >>
         simp[fmp_inserted_op_def] >>
         qexistsl_tac [`bb`, `ctx`, `fn`, `s.vs_inst_idx`, `infos`, `runner`] >>
         qpat_assum `Abbrev (root = _)` (fn th => PURE_REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
         `q + d < fmp_stage_tidx (fmp_stage_plan infos ctx fn)
            (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions (SUC s.vs_inst_idx)` by
           (`(EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> SETFMP` by
              metis_tac[] >>
            mp_tac (Q.INST [`idx` |-> `s.vs_inst_idx`, `insts` |-> `bb.bb_instructions`,
              `plan` |-> `fmp_stage_plan infos ctx fn`, `lbl` |-> `lbl`,
              `root` |-> `fmp_stage_root_at infos ctx fn lbl`] fmp_cov_tidx_lt) >>
            simp[Abbr `q`, Abbr `d`, arithmeticTheory.ADD_COMM]) >>
         Cases_on `restored` >>
         Cases_on `(lbl,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)` >>
         gvs[fmp_inserted_op_def, Abbr `d`, Abbr `q`] >> rw[] >> gvs[]) >>
      gvs[get_instruction_def]) >>
  `pre_fmp_opcode inst.inst_opcode` by
    (fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by gvs[] >>
      drule_all fmp_stage_invoke_at >>
      disch_then (qx_choose_then `b` (qx_choose_then `j`
        (MAP_EVERY assume_tac o CONJUNCTS))) >>
      drule_all (Q.INST [`plan` |-> `fmp_stage_plan infos ctx fn`] fmp_invoke_root_offset) >>
      strip_tac >>
      `j = t.vs_inst_idx` by (fs[Abbr `q`, Abbr `d`]) >>
      `ti = EL j b.bb_instructions` by gvs[get_instruction_def] >>
      `(EL j b.bb_instructions).inst_opcode = INVOKE` by
        (qpat_x_assum `(_ /\ _) \/ (?sp sp'. _)` strip_assume_tac
         >- gvs[] >>
         drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[]) >>
      gvs[]) >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> DALLOCA /\
   (EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> INVOKE /\
   (EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> RETPC_PARAM /\
   pre_fmp_opcode (EL s.vs_inst_idx bb.bb_instructions).inst_opcode` by gvs[] >>
  `bb_well_formed bb` by
    (qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
       (assume_tac o MATCH_MP venomExecProofsTheory.lookup_block_MEM) >>
     fs[wf_function_def]) >>
  drule_all fmp_stage_kept_inst_at >> strip_tac >>
  gvs[get_instruction_def, Abbr `q`, Abbr `d`]
QED

(* Proof before the SETFMP redraft - scratch break count, job 2003625 proof
Proof
  strip_tac >>
  `o1_fn_shape C fn /\ o1_fn_shape C4 fn'` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn')` by
    fs[o1_fn_shape_def, wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by metis_tac[active_inst_block_lookup] >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
  Cases_on `in_revert_forward fn s`
  >- (drule_all cut_point_forward >> simp[lowered_mem_fact_def, lowered_mem_ok_def]) >>
  drule_all focus_fmp_cut_fetched_opcode >>
  disch_then (DISJ_CASES_THEN assume_tac)
  >- (irule cut_point_quiet >> simp[]) >>
  pop_assum strip_assume_tac
  >- (irule cut_point_quiet >> simp[]) >>
  qpat_x_assum `ti = inst` SUBST_ALL_TAC >>
  `pre_fmp_opcode inst.inst_opcode` by
    (fs[pre_fmp_ops_def, EVERY_MEM] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  Cases_on `MEM inst.inst_opcode [INVOKE; PHI]`
  >- (irule cut_point_quiet >> simp[]) >>
  `EVERY (\(off,len). len = 0 \/ off + len <= eom \/ w2n t.vs_initial_fmp <= off)
     (inst_mem_ranges inst t)` by
    (irule focus_fmp_cut_kept_ranges >>
     qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (irule_at Any) >>
     qpat_assum `ptr_use_static_ok _ _ _` (irule_at Any) >>
     qpat_assum `o1_fn_shape C fn` (irule_at Any) >>
     gvs[pre_fmp_opcode_def]) >>
  gvs[lowered_mem_fact_def, lowered_mem_ok_def]
QED
*)
Theorem focus_fmp_cut_point_memory:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C4 /\
  o1_ctx_shape C /\ o1_ctx_shape C4 /\ o1_fn_row 3 fn /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name C4.ctx_functions = SOME fn' /\
  active_inst fn inst s /\ active_inst fn' ti t /\
  inst.inst_opcode <> SETFMP /\
  fmp_stage_rel D C4 sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  wf_function fn /\ make_ssa_input_ok fn /\ pre_fmp_syntax_ok fn /\
  fn.fn_fmp_signature = NONE /\ ptr_use_static_ok P (fn_pv P fn) inst /\
  FDOM G SUBSET fn_pv P fn /\ taint_ok fn tn inst s /\ access_ok eom G fn inst s /\
  (!v. inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
       IS_SOME (lookup_var v s)) ==>
  lowered_mem_fact eom C4 fn' ti t
Proof
  strip_tac >>
  `o1_fn_shape C fn /\ o1_fn_shape C4 fn'` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn')` by
    fs[o1_fn_shape_def, wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by metis_tac[active_inst_block_lookup] >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by metis_tac[active_inst_block_lookup] >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
  Cases_on `in_revert_forward fn s`
  >- (drule_all cut_point_forward >> simp[lowered_mem_fact_def, lowered_mem_ok_def]) >>
  drule_all focus_fmp_cut_fetched_opcode >>
  disch_then (REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC)
  >- (irule cut_point_quiet >> simp[])
  >- (irule cut_point_quiet >> simp[]) >>
  qpat_x_assum `ti = inst` SUBST_ALL_TAC >>
  `pre_fmp_opcode inst.inst_opcode` by
    (fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  Cases_on `MEM inst.inst_opcode [INVOKE; PHI]`
  >- (irule cut_point_quiet >> simp[]) >>
  `EVERY (\(off,len). len = 0 \/ off + len <= eom \/ w2n t.vs_initial_fmp <= off)
     (inst_mem_ranges inst t)` by
    (irule focus_fmp_cut_kept_ranges >>
     qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (irule_at Any) >>
     qpat_assum `ptr_use_static_ok _ _ _` (irule_at Any) >>
     qpat_assum `o1_fn_shape C fn` (irule_at Any) >>
     gvs[fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
  gvs[lowered_mem_fact_def, lowered_mem_ok_def]
QED
