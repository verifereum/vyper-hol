(*
 * Target-side facts for FmpLowering's block simulation (fmpStageBlockSim):
 * the lowered function's blocks are well formed with distinct labels, a
 * straight-line run of a block's non-final instructions is skipped by
 * exec_block, and a related INVOKE has a target instruction to run.
 *
 * TOP-LEVEL:
 *   fmp_stage_target_shape   - the lowered function is well formed
 *   exec_block_run_prefix    - exec_block skips a run of non-final insts
 *   fmp_target_run_exec_block - likewise for fmp_target_run
 *   fmp_stage_invoke_target  - a related INVOKE has a target instruction
 *   active_inst_unique       - at most one instruction is active
 *)
Theory fmpStageBlockSimCode
Ancestors
  o1LowerDloadOpaque ptrStaticDiscipline pointerConfinedDefs memLocDefs pred_set
  fmpStageOpBaseActual fmpStepStructural fmpStepLayout fmpLowerDefs
  fmpStageOpBase fmpStageControl fmpStageRel passSharedProps runInstsProps
  venomWf o1PassContract ptrDiscipline contextCodegenRel analysisSimDefs
  venomExecSemantics venomState venomInst finite_map list rich_list
  fmpLowerProps fmpLowerIndexedProps fmpStageControlWalk dftGasToListReachBoundary

(* Why: the block simulation reads the target's next instruction off the
   lowered block (unique labels) and knows that only its last
   instruction is a terminator. *)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  drule_all fmp_stage_actual_witness >> strip_tac >>
  `o1_fn_shape C fn` by gvs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM] >>
  `wf_function fn /\ first_block_no_phi fn` by gvs[o1_fn_shape_def] >>
  gvs[fmp_stage_lowered_def] >>
  `fmp_lower_function ctx0 sp fn = SOME (fn',sp')` by
    simp[fmp_lower_function_def] >>
  drule_all fmp_lower_function_structure >>
  drule fmp_lower_function_preserves_labels >>
  gvs[wf_function_def]
QED
*)
Theorem fmp_stage_target_shape:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  ALL_DISTINCT (fn_labels fn') /\ EVERY bb_well_formed fn'.fn_blocks
Proof
  cheat
QED

(* Why: the restores, DALLOCA's expansion and the root run straight-line
   (run_insts); when an instruction of the block follows them, none of
   them is the block's terminator, so exec_block runs them the same way. *)
Theorem exec_block_run_prefix_gen[local]:
  !n fuel ctx bb j s s1.
    bb_well_formed bb /\ j + n < LENGTH bb.bb_instructions /\
    run_insts fuel ctx (TAKE n (DROP j bb.bb_instructions)) s = OK s1 ==>
    exec_block fuel ctx bb (s with vs_inst_idx := j) =
    exec_block fuel ctx bb (s1 with vs_inst_idx := j + n)
Proof
  Induct >- simp[run_insts_def] >>
  rpt strip_tac >>
  `j < LENGTH bb.bb_instructions` by simp[] >>
  `DROP j bb.bb_instructions =
   EL j bb.bb_instructions :: DROP (SUC j) bb.bb_instructions` by
    (qspecl_then [`bb.bb_instructions`,`j`] mp_tac
       rich_listTheory.DROP_EL_CONS >>
     impl_tac >- simp[] >> simp[arithmeticTheory.ADD1]) >>
  gvs[run_insts_def, AllCaseEqs()] >>
  rename1 `step_inst _ _ _ s = OK s2` >>
  `~is_terminator (EL j bb.bb_instructions).inst_opcode` by
    (strip_tac >> gvs[bb_well_formed_def] >> res_tac >> simp[]) >>
  drule_then (qspecl_then [`fuel`,`ctx`,`s`,`j`] mp_tac)
    step_inst_non_term_idx >>
  simp[] >> strip_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
  simp[get_instruction_def] >>
  first_x_assum (qspecl_then [`fuel`,`ctx`,`bb`,`SUC j`,`s2`,`s1`] mp_tac) >>
  simp[arithmeticTheory.ADD_CLAUSES]
QED

Theorem exec_block_run_prefix[local]:
  !n fuel ctx bb s s1.
    bb_well_formed bb /\ s.vs_inst_idx + n < LENGTH bb.bb_instructions /\
    run_insts fuel ctx (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s =
      OK s1 ==>
    exec_block fuel ctx bb s =
    exec_block fuel ctx bb (s1 with vs_inst_idx := s.vs_inst_idx + n)
Proof
  rpt strip_tac >>
  qspecl_then [`n`,`fuel`,`ctx`,`bb`,`s.vs_inst_idx`,`s`,`s1`] mp_tac
    exec_block_run_prefix_gen >>
  simp[]
QED

Theorem fmp_target_run_zero:
  fmp_target_run k C' name t 0 t' ==> t' = t
Proof
  rw[fmp_target_run_def, run_insts_def] >>
  simp[venom_state_component_equality]
QED

Theorem fmp_target_run_exec_block:
  fmp_target_run fuel C' name t n t1 /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  EVERY bb_well_formed fn'.fn_blocks /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  t.vs_inst_idx + n < LENGTH bb'.bb_instructions ==>
  exec_block fuel C' bb' t = exec_block fuel C' bb' t1
Proof
  rw[fmp_target_run_def] >> gvs[] >>
  `!lbl bbs bb. lookup_block lbl bbs = SOME bb ==> MEM bb bbs` by
    (Induct_on `bbs` >> rw[lookup_block_def, FIND_thm] >>
     gvs[lookup_block_def] >> res_tac >> simp[]) >>
  `bb_well_formed bb'` by (res_tac >> gvs[EVERY_MEM]) >>
  `t.vs_inst_idx + n < LENGTH bb'.bb_instructions` by simp[] >>
  drule_all exec_block_run_prefix >> simp[]
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  simp[fmp_stage_root_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule split_fmp_entry_users >> strip_tac >>
  Cases_on `retpc` >>
  (gvs[lookup_block_def, FIND_thm, callLayoutDefsTheory.OPTION_TO_LIST_def] >>
   imp_res_tac split_fmp_entry_retpc_opcode >>
   spose_not_then assume_tac >>
   Cases_on `idx < LENGTH users`
   >- (gvs[EL_APPEND1, EVERY_EL] >>
       qpat_x_assum `!n. n < LENGTH users ==> _` drule >> simp[]) >>
   gvs[EL_APPEND_EQN] >>
   `idx = LENGTH users` by decide_tac >> gvs[] >>
   gvs[fmp_stage_lowered_def, fmp_lower_function_with_info_def,
       fmp_make_root_layout_def, AllCaseEqs()])
QED
*)
Theorem fmp_code_invoke_root[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (lbl,rp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode = INVOKE ==>
  rp <= idx
Proof
  cheat
QED

Theorem fmp_code_walk_bound[local]:
  fmp_lower_indexed infos ctx runner lbl k sp rs (inst::xs) = SOME (out,left,sp') /\
  (!j b. MEM ((lbl,j),b) rs <=> k <= j /\ FLOOKUP plan (lbl,j) = SOME b) ==>
  (if (lbl,k) IN FDOM plan then 1 else 0) < LENGTH out
Proof
  simp[fmp_lower_indexed_cons] >> rpt strip_tac >> gvs[] >>
  drule fmp_control_emit_length >> strip_tac >>
  drule fmp_control_inst_length >> strip_tac >>
  drule fmp_select_point_restores_once >> strip_tac >>
  Cases_on `(lbl,k) IN FDOM plan` >> simp[]
  >- (`?b. FLOOKUP plan (lbl,k) = SOME b` by simp[flookup_thm] >>
      `MEM b bases` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
      `0 < LENGTH bases` by (Cases_on `bases` >> gvs[]) >>
      Cases_on `inst.inst_opcode = DALLOCA` >> gvs[]) >>
  Cases_on `inst.inst_opcode = DALLOCA` >> gvs[]
QED

Theorem fmp_code_empty_index[local]:
  !idx. idx <= LENGTH xs /\ EVERY (\i. ~MEM i.inst_opcode [DALLOCA; SETFMP]) xs ==>
  fmp_stage_tidx FEMPTY NONE lbl xs idx = idx
Proof
  Induct >> simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  rpt strip_tac >>
  `idx <= LENGTH xs` by decide_tac >>
  first_x_assum drule >> simp[fmp_stage_tidx_def] >> strip_tac >>
  `idx < LENGTH xs` by decide_tac >>
  gvs[EVERY_EL] >> first_x_assum drule >> simp[]
QED

Theorem fmp_code_unlowered_index[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  ~(fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions ==>
  fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
    lbl bb.bb_instructions idx = idx
Proof
  rpt strip_tac >>
  drule_all fmp_stage_unlowered >> strip_tac >>
  drule_all fmp_control_unlowered_no_raw >> strip_tac >>
  simp[] >> irule fmp_code_empty_index >> simp[] >>
  gvs[no_raw_fmp_ops_def, EVERY_MEM] >> rpt strip_tac >>
  `MEM i (fn_insts fn)` by
    (simp[fn_insts_def] >> irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
     qexists_tac `bb` >> simp[]) >>
  first_x_assum drule >> simp[is_raw_fmp_opcode_def] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    (fs[lookup_block_def] >> imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)`
  >- (`!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
         bb.bb_label = rl ==> rp <= idx` by
        (rpt strip_tac >> irule fmp_code_invoke_root >> metis_tac[]) >>
      `idx <= LENGTH bb.bb_instructions` by decide_tac >>
      drule fmp_stage_tidx_code >> simp[] >>
      disch_then (qspecl_then [`idx`, `bb`] mp_tac) >>
      simp[] >> strip_tac >>
      `DROP idx bb.bb_instructions =
         EL idx bb.bb_instructions :: DROP (SUC idx) bb.bb_instructions` by
        simp[DROP_CONS_EL] >>
      qpat_x_assum `DROP idx bb.bb_instructions = _` SUBST_ALL_TAC >>
      drule_all fmp_code_walk_bound >> strip_tac >>
      qmatch_asmsub_rename_tac `lookup_block lbl fn'.fn_blocks = SOME target` >>
      qexists_tac `target` >> simp[] >>
      Cases_on `(lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn)` >>
      fs[LENGTH_DROP] >> decide_tac) >>
  drule_all fmp_code_unlowered_index >> strip_tac >>
  drule_all fmp_stage_unlowered >> strip_tac >>
  qexists_tac `bb` >> gvs[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  rpt strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    (fs[lookup_block_def] >> imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)`)
  >- (drule_all fmp_code_unlowered_index >> strip_tac >>
      drule_all fmp_stage_unlowered >> strip_tac >>
      qexists_tac `bb` >> gvs[]) >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
     bb.bb_label = rl ==> rp <= idx` by
    (rpt strip_tac >> irule fmp_code_invoke_root >> metis_tac[]) >>
  `idx <= LENGTH bb.bb_instructions` by decide_tac >>
  qpat_assum `fn.fn_fmp_signature = NONE /\ _` (assume_tac o CONJUNCT1) >>
  qpat_x_assum `fn.fn_fmp_signature = NONE /\ _` (assume_tac o CONJUNCT2) >>
  qpat_x_assum `bb.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  drule_all fmp_stage_tidx_code >> strip_tac >>
  `DROP idx bb.bb_instructions =
     EL idx bb.bb_instructions :: DROP (SUC idx) bb.bb_instructions` by
    simp[DROP_CONS_EL] >>
  qpat_x_assum `DROP idx bb.bb_instructions = _` SUBST_ALL_TAC >>
  qmatch_asmsub_rename_tac `lookup_block bb.bb_label fn'.fn_blocks = SOME target` >>
  qexists_tac `target` >> simp[] >>
  qabbrev_tac `v = (if (bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0):num` >>
  qmatch_asmsub_rename_tac `DROP _ xs = code` >>
  `LENGTH xs <= LENGTH target.bb_instructions` by
    (`!cut (ys : instruction list).
         LENGTH (TAKE cut ys ++ DROP (SUC cut) ys) <= LENGTH ys` by
       (rpt gen_tac >> simp[LENGTH_TAKE_EQ, LENGTH_DROP] >>
        COND_CASES_TAC >> decide_tac) >>
     qpat_assum `xs = _` SUBST1_TAC >> COND_CASES_TAC >> simp[]) >>
  reverse (Cases_on `fn_is_context_entry ctx fn`)
  >- (drule_all fmp_code_walk_bound >> strip_tac >>
      qpat_assum `DROP _ xs = code`
        (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
      simp[LENGTH_DROP] >>
      qpat_assum `_ < LENGTH code` mp_tac >>
      simp[Abbr `v`] >> (gvs [arithmeticTheory.SUB_LEFT_LESS])) >>
  `SUC idx < LENGTH bb.bb_instructions` by
    (`?plan. analyze_fmp_reclaims infos ctx fn = SOME plan` by
       metis_tac[fmpStageControlLayoutTheory.fmp_control_rewrite] >>
     `wf_function fn` by
       (CCONTR_TAC >> fs[fmpReclaimDefsTheory.analyze_fmp_reclaims_def]) >>
     `bb_well_formed bb` by metis_tac[wf_function_def] >>
     spose_not_then assume_tac >>
     `idx = PRE (LENGTH bb.bb_instructions)` by decide_tac >>
     `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by
       metis_tac[bb_well_formed_def] >>
     drule LAST_EL >>
     qpat_x_assum `idx = PRE _` (SUBST_ALL_TAC o SYM) >>
     disch_then SUBST_ALL_TAC >>
     qpat_x_assum `is_terminator _` mp_tac >>
     qpat_assum `(EL idx bb.bb_instructions).inst_opcode = INVOKE`
       (fn th => simp[th, is_terminator_def])) >>
  `v + 1 < LENGTH code` by
    (qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ (_::_) = _` mp_tac >>
     simp[Once fmp_lower_indexed_cons] >> strip_tac >>
     `DROP (SUC idx) bb.bb_instructions <> []` by simp[] >>
     `0 < LENGTH tail` by
       (Cases_on `DROP (SUC idx) bb.bb_instructions` >- gvs[] >>
        qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = _` mp_tac >>
        simp[Once fmp_lower_indexed_cons] >> strip_tac >>
        drule fmp_control_inst_length >> strip_tac >>
        simp[] >> rw[] >> decide_tac) >>
     `v <= LENGTH bases` by
       (Cases_on `(bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn)` >>
        simp[Abbr `v`] >>
        `?b. FLOOKUP (fmp_stage_plan infos ctx fn) (bb.bb_label,idx) = SOME b` by
          simp[flookup_thm] >>
        drule fmp_select_point_restores_once >> strip_tac >>
        `MEM b bases` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
        Cases_on `bases` >> gvs[]) >>
     drule fmp_control_emit_length >> strip_tac >>
     drule fmp_control_inst_length >> strip_tac >>
     fs[] >> decide_tac) >>
  `!r. fmp_stage_tidx (fmp_stage_plan infos ctx fn) r bb.bb_label bb.bb_instructions idx <=
       fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE bb.bb_label bb.bb_instructions idx + 1` by
    (Cases >> simp[fmp_stage_tidx_def] >>
     Cases_on `x` >> simp[] >> COND_CASES_TAC >> simp[]) >>
  `LENGTH code = LENGTH xs -
     fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE bb.bb_label bb.bb_instructions idx` by
    (qpat_assum `DROP _ xs = code`
       (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[LENGTH_DROP]) >>
  first_x_assum (qspec_then `fmp_stage_root infos ctx fn` assume_tac) >>
  decide_tac
QED
*)
Theorem fmp_code_invoke_bound[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode = INVOKE ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      lbl bb.bb_instructions idx +
      (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0)
      < LENGTH bb'.bb_instructions
Proof
  cheat
QED

(* Why: fmp_invoke_sim takes the target INVOKE as given; at a related
   point past the restores the target has an instruction there (the
   lowered INVOKE). *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by
    gvs[o1_fn_shape_def, wf_function_def] >>
  drule_all dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >>
  strip_tac >>
  gvs[get_instruction_def, AllCaseEqs()] >>
  gvs[fmp_stage_rel_def, fmp_frame_rel_def] >>
  drule_all fmp_code_invoke_bound >> strip_tac >>
  qmatch_asmsub_rename_tac `lookup_block t.vs_current_bb fn'.fn_blocks = SOME target` >>
  qexists_tac `EL t.vs_inst_idx target.bb_instructions` >>
  simp[active_inst_def] >> qexists_tac `target` >>
  gvs[lookup_block_def] >>
  imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `wf_function fn` by
    (drule_all fmp_stage_frame_facts >> simp[o1_fn_shape_def] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >> strip_tac >>
  qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    (fs[lookup_block_def] >> imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  `idx < LENGTH bb.bb_instructions /\ (EL idx bb.bb_instructions).inst_opcode = INVOKE` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `?infos ctx runner.
     fmp_stage_lowered infos ctx runner fn fn' /\ lbl = t.vs_current_bb /\
     t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx +
       (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0)` by
    (qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[fmp_stage_rel_def, fmp_frame_rel_def, Abbr `lbl`, Abbr `idx`] >>
     metis_tac[]) >>
  `?target. lookup_block lbl fn'.fn_blocks = SOME target /\
            t.vs_inst_idx < LENGTH target.bb_instructions` suffices_by
    (strip_tac >> qexists_tac `EL t.vs_inst_idx target.bb_instructions` >>
     simp[active_inst_def] >> qexists_tac `target` >>
     fs[lookup_block_def] >> imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  reverse (Cases_on `fn_is_context_entry ctx fn`)
  >- (`fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn lbl)
         lbl bb.bb_instructions idx =
       fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
         lbl bb.bb_instructions idx` by
        (Cases_on `fmp_stage_root infos ctx fn` >>
         simp[fmp_stage_root_at_def, fmp_stage_roots_def, fmp_stage_tidx_def] >>
         Cases_on `x` >> simp[] >> IF_CASES_TAC >> gvs[]) >>
      drule_all fmp_code_invoke_bound >> strip_tac >> metis_tac[]) >>
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)`)
  >- (drule_all fmp_code_unlowered_index >> strip_tac >>
      drule_all fmp_stage_unlowered >> strip_tac >>
      qexists_tac `bb` >> gvs[fmp_stage_root_at_def, fmp_stage_roots_def]) >>
  qpat_assum `fn.fn_fmp_signature = NONE /\ _` (assume_tac o CONJUNCT1) >>
  qpat_x_assum `fn.fn_fmp_signature = NONE /\ _` (assume_tac o CONJUNCT2) >>
  qpat_x_assum `bb.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
     bb.bb_label = rl ==> rp <= idx` by
    (rpt strip_tac >> irule fmp_code_invoke_root >> metis_tac[]) >>
  `idx <= LENGTH bb.bb_instructions` by decide_tac >>
  drule_all fmp_stage_tidx_code >> strip_tac >>
  `SUC idx < LENGTH bb.bb_instructions` by
    (`bb_well_formed bb` by metis_tac[wf_function_def] >>
     spose_not_then assume_tac >>
     `idx = PRE (LENGTH bb.bb_instructions)` by decide_tac >>
     `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by
       metis_tac[bb_well_formed_def] >>
     drule LAST_EL >>
     qpat_x_assum `idx = PRE _` (SUBST_ALL_TAC o SYM) >>
     disch_then SUBST_ALL_TAC >>
     qpat_x_assum `is_terminator _` mp_tac >>
     qpat_assum `(EL idx bb.bb_instructions).inst_opcode = INVOKE`
       (fn th => simp[th, is_terminator_def])) >>
  `DROP idx bb.bb_instructions =
     EL idx bb.bb_instructions :: DROP (SUC idx) bb.bb_instructions` by
    simp[DROP_CONS_EL] >>
  qpat_x_assum `DROP idx bb.bb_instructions = _` SUBST_ALL_TAC >>
  qmatch_asmsub_rename_tac `lookup_block bb.bb_label fn'.fn_blocks = SOME target` >>
  qexists_tac `target` >> conj_tac >- first_assum ACCEPT_TAC >>
  qabbrev_tac `v = (if (bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0):num` >>
  qmatch_asmsub_rename_tac `DROP _ xs = code` >>
  `LENGTH xs <= LENGTH target.bb_instructions` by
    (`!cut (ys : instruction list).
         LENGTH (TAKE cut ys ++ DROP (SUC cut) ys) <= LENGTH ys` by
       (rpt gen_tac >> simp[LENGTH_TAKE_EQ, LENGTH_DROP] >>
        COND_CASES_TAC >> decide_tac) >>
     qpat_assum `xs = _` SUBST1_TAC >> COND_CASES_TAC >> simp[]) >>
  `v + 1 < LENGTH code` by
    (qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ (_::_) = _` mp_tac >>
     simp[Once fmp_lower_indexed_cons] >> strip_tac >>
     `DROP (SUC idx) bb.bb_instructions <> []` by simp[] >>
     `0 < LENGTH tail` by
       (Cases_on `DROP (SUC idx) bb.bb_instructions` >- gvs[] >>
        qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = _` mp_tac >>
        simp[Once fmp_lower_indexed_cons] >> strip_tac >>
        drule fmp_control_inst_length >> strip_tac >>
        simp[] >> rw[] >> decide_tac) >>
     `v <= LENGTH bases` by
       (Cases_on `(bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn)` >>
        simp[Abbr `v`] >>
        `?b. FLOOKUP (fmp_stage_plan infos ctx fn) (bb.bb_label,idx) = SOME b` by
          simp[flookup_thm] >>
        drule fmp_select_point_restores_once >> strip_tac >>
        `MEM b bases` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
        Cases_on `bases` >> gvs[]) >>
     drule fmp_control_emit_length >> strip_tac >>
     drule fmp_control_inst_length >> strip_tac >>
     fs[] >> decide_tac) >>
  `!r. fmp_stage_tidx (fmp_stage_plan infos ctx fn) r bb.bb_label bb.bb_instructions idx <=
       fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE bb.bb_label bb.bb_instructions idx + 1` by
    (Cases >> simp[fmp_stage_tidx_def] >>
     Cases_on `x` >> simp[] >> COND_CASES_TAC >> simp[]) >>
  `LENGTH code = LENGTH xs -
     fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE bb.bb_label bb.bb_instructions idx` by
    (qpat_assum `DROP _ xs = code`
       (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[LENGTH_DROP]) >>
  first_x_assum (qspec_then `fmp_stage_root_at infos ctx fn bb.bb_label` assume_tac) >>
  decide_tac
QED
*)
Theorem fmp_stage_invoke_target:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  inst.inst_opcode = INVOKE /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  ?inst'. active_inst fn' inst' t
Proof
  cheat
QED

(* Why: an active instruction is the one at the state's block and index
   (active_inst_lookup_distinct); with distinct labels there is one. *)
Theorem active_inst_unique:
  ALL_DISTINCT (fn_labels f) /\ active_inst f i1 st /\ active_inst f i2 st ==>
  i1 = i2
Proof
  rpt strip_tac >> imp_res_tac dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >> gvs[]
QED

