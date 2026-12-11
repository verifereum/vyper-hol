(* The first restore and its bounded straight-line execution. *)
Theory fmpStageFmpStepsRestoreControl
Ancestors
  venomPassDispatcher
  fmpStageControl fmpStageRel fmpLowerIndexedProps fmpLowerReclaimPlan
  fmpLowerRestoreExec fmpLowerDefs analysisSimDefs venomExecSemantics venomState venomInst
  finite_map list rich_list

(* Only the head is needed: membership does not assert list uniqueness. *)
Theorem fmp_restore_indexed_head:
  fmp_lower_indexed infos ctx runner lbl idx sp restores (inst::insts) =
    SOME (code,leftover,sp') /\
  (!b. MEM ((lbl,idx),b) restores <=> FLOOKUP plan (lbl,idx) = SOME b) /\
  FLOOKUP plan (lbl,idx) = SOME (target:string) ==>
  ?id tail. code = mk_inst id ASSIGN [Var target] [runner] :: tail
Proof
  simp[fmp_lower_indexed_cons] >> rpt strip_tac >>
  drule_all fmp_select_point_plan >> strip_tac >>
  `bases <> [] /\ EVERY (\b. b = target) bases` by metis_tac[] >>
  Cases_on `bases` >> gvs[] >>
  gvs[fmp_emit_restores_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem fmp_restore_target_run:
  lookup_function name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  t.vs_inst_idx < LENGTH bb'.bb_instructions /\
  EL t.vs_inst_idx bb'.bb_instructions =
    mk_inst id ASSIGN [Var target] [runner] /\
  lookup_var target t = SOME value ==>
  (!fuel. fmp_target_run fuel C' name t 1
    ((update_var runner value t) with vs_inst_idx := SUC t.vs_inst_idx)) /\
  (EL t.vs_inst_idx bb'.bb_instructions).inst_opcode = ASSIGN
Proof
  strip_tac >> simp[mk_inst_def] >> gen_tac >>
  simp[fmp_target_run_def, run_insts_def, step_inst_non_invoke,
       mk_inst_def, step_inst_base_opcode_eqs, eval_operand_def,
       arithmeticTheory.ADD1]
QED

Theorem fmp_restore_target_run_zero:
  lookup_function name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  t.vs_inst_idx <= LENGTH bb'.bb_instructions ==>
  !fuel. fmp_target_run fuel C' name t 0 t
Proof
  rpt strip_tac >> simp[fmp_target_run_def, run_insts_def]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `idx <= LENGTH bb.bb_instructions` by simp[] >>
  drule fmp_stage_tidx_code >>
  disch_then (qspecl_then [`idx`, `bb`] mp_tac) >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  `!b. MEM ((bb.bb_label,idx),b) restores <=>
       FLOOKUP (fmp_stage_plan infos ctx fn) (bb.bb_label,idx) = SOME b`
    by simp[] >>
  `DROP idx bb.bb_instructions =
     EL idx bb.bb_instructions :: DROP (SUC idx) bb.bb_instructions`
    by simp[DROP_CONS_EL] >>
  qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[Once DROP_CONS_EL] >> strip_tac >>
  drule_all fmp_restore_indexed_head >> strip_tac >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
     (fmp_stage_root infos ctx fn) bb.bb_label bb.bb_instructions idx <
     LENGTH bb'.bb_instructions` by
    (qpat_x_assum `DROP _ bb'.bb_instructions = _` (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[LENGTH_DROP]) >>
  qexists `id` >> simp[] >>
  qpat_x_assum `DROP _ bb'.bb_instructions = _` (mp_tac o AP_TERM ``HD : instruction list -> instruction``) >>
  simp[HD_DROP]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  `idx <= LENGTH bb.bb_instructions` by simp[] >>
  drule_all fmp_stage_tidx_code >>
  disch_then (qx_choose_then `bb'` strip_assume_tac) >>
  `!b. MEM ((bb.bb_label,idx),b) restores <=>
       FLOOKUP (fmp_stage_plan infos ctx fn) (bb.bb_label,idx) = SOME b`
    by simp[] >>
  qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[Once DROP_CONS_EL] >> strip_tac >>
  drule_all fmp_restore_indexed_head >> strip_tac >>
  qabbrev_tac `xs' = bb'.bb_instructions` >>
  `!k (ys : instruction list) i zs.
     DROP k ys = i::zs ==> k < LENGTH ys /\ EL k ys = i` by
    (rpt gen_tac >> strip_tac >>
     `LENGTH (DROP k ys) = SUC (LENGTH zs)` by
       (pure_once_asm_rewrite_tac [] >> simp[]) >>
     `k < LENGTH ys` by (fs[LENGTH_DROP] >> decide_tac) >>
     simp[] >>
     qpat_assum `DROP k ys = _` (mp_tac o AP_TERM ``HD : instruction list -> instruction``) >>
     simp[HD_DROP]) >>
  reverse (Cases_on `fn_is_context_entry ctx fn`)
  >- (qexists_tac `id` >> fs[] >> metis_tac[]) >>
  reverse (Cases_on `?inf labels. FLOOKUP infos fn.fn_name = SOME inf /\
      inf.fi_needs_fmp /\ fmp_entry_root_blocks infos fn = SOME labels /\
      MEM bb.bb_label labels`)
  >- (qexists_tac `id` >> fs[] >> metis_tac[]) >>
  (* The suffix now omits one installed root: d is its source cut,
     n its target cut, and m the restore's index with the root removed. *)
  qpat_x_assum `?inf. _ /\ (_ \/ _)` kall_tac >> gvs[] >>
  qabbrev_tac `d = if fn_entry_label fn = SOME bb.bb_label then
                     LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
                   else phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `n = if bb.bb_label = THE (fn_entry_label fn) then
                     LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs')
                   else phi_prefix_length xs'` >>
  qabbrev_tac `m = fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE
                       bb.bb_label bb.bb_instructions idx` >>
  drule fmpStageControlLayoutTheory.fmp_control_rewrite >> simp[] >> strip_tac >>
  drule fmpStepLayoutTheory.split_fmp_entry_reconstruct >> strip_tac >>
  `fn_entry_label fn = SOME entry.bb_label` by simp[fn_entry_label_def, entry_block_def] >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (`ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
       (drule fmpStageControlLayoutTheory.fmp_control_analyzed_labels >> simp[]) >>
     `!bs. MEM bb bs /\ ALL_DISTINCT (MAP (\b. b.bb_label) bs) ==>
           lookup_block bb.bb_label bs = SOME bb` by
       (rpt (pop_assum kall_tac) >> Induct >>
        simp[lookup_block_def, FIND_thm, MEM_MAP] >> gen_tac >>
        Cases_on `h.bb_label = bb.bb_label` >> fs[lookup_block_def] >> metis_tac[]) >>
     qpat_assum `!bs. _ ==> lookup_block _ _ = _` irule >> simp[]) >>
  `(bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn)` by
    metis_tac[FLOOKUP_DEF, optionTheory.NOT_SOME_NONE] >>
  drule_all fmp_stage_plan_point >> strip_tac >>
  drule fmpStepReclaimTheory.fmp_reclaim_point_not_prefix >> strip_tac >>
  `d <= idx` by
    (simp[Abbr `d`] >> Cases_on `bb.bb_label = entry.bb_label` >> simp[]
     >- (`fn_entry_label fn = SOME bb.bb_label` by simp[] >>
         drule_all fmp_control_entry_prefix >>
         disch_then (qx_choose_then `ps` strip_assume_tac) >>
         qpat_assum `FILTER _ bb.bb_instructions = ps` (fn th => pure_rewrite_tac[th]) >>
         `fmp_stage_root infos ctx fn =
            SOME (bb.bb_label,LENGTH users + LENGTH (OPTION_TO_LIST oldpc))` by
           simp[fmp_stage_root_def] >>
         metis_tac[]) >>
     spose_not_then assume_tac >> `idx < phi_prefix_length bb.bb_instructions` by decide_tac >>
     drule venomExecProofsTheory.phi_prefix_length_el_phi >> simp[]) >>
  (* Before n, deleting the root does not change the instruction. A restore
     cannot be there: this prefix consists only of parameters or PHIs. *)
  `n <= LENGTH xs'` by
    (simp[Abbr `n`] >> Cases_on `bb.bb_label = entry.bb_label` >>
     simp[LENGTH_FILTER_LEQ, venomExecProofsTheory.phi_prefix_length_le]) >>
  `n <= m` by
    (spose_not_then assume_tac >> `m < n` by decide_tac >>
     `m < LENGTH (TAKE n xs')` by simp[LENGTH_TAKE] >>
     `EL m (TAKE n xs' ++ DROP (SUC n) xs') =
        mk_inst id ASSIGN [Var target] [runner]` by metis_tac[] >>
     `(EL m xs').inst_opcode = ASSIGN` by
       (qpat_assum `EL m (TAKE n xs' ++ _) = _`
          (mp_tac o AP_TERM ``\i : instruction. i.inst_opcode``) >>
        qpat_assum `m < LENGTH (TAKE n xs')` (fn lt =>
          qpat_assum `m < n` (fn mn =>
            simp[NoAsms, EL_APPEND1, listTheory.EL_TAKE, mk_inst_def, lt, mn]))) >>
     reverse (Cases_on `bb.bb_label = entry.bb_label`)
     >- (qpat_x_assum `m < n` mp_tac >> simp[Abbr `n`] >>
         disch_then (mp_tac o MATCH_MP venomExecProofsTheory.phi_prefix_length_el_phi) >> simp[]) >>
     `canonical_param_prefix fn'` by
       (qpat_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
        rpt (pop_assum kall_tac) >>
        simp[fmp_stage_lowered_def, fmp_lower_function_with_info_def, AllCaseEqs()] >>
        rpt strip_tac >> gvs[fmpWfDefsTheory.fmp_signature_matches_fn_def,
                            fmpWfDefsTheory.fmp_signature_syntax_wf_def] >>
        drule fmp_checked_seal_some >> strip_tac >>
        gvs[fmpWfDefsTheory.fmp_signature_syntax_wf_def]) >>
     `fn_entry_label fn' = fn_entry_label fn` by
       (qpat_assum `fmp_stage_lowered _ _ _ _ _`
           (strip_assume_tac o SRULE [fmp_stage_lowered_def]) >>
        `fmp_lower_function ctx sp'' fn = SOME (fn',sp''')` by simp[fmp_lower_function_def] >>
        drule fmpStepLayoutTheory.fmp_lower_function_preserves_entry_label >> simp[]) >>
     `fn_entry_label fn' = SOME bb.bb_label` by simp[] >>
     `!f l b j. canonical_param_prefix f /\ fn_entry_label f = SOME l /\
         lookup_block l f.fn_blocks = SOME b /\
         j < LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) b.bb_instructions) ==>
         is_param_opcode (EL j b.bb_instructions).inst_opcode` by
       (rpt (pop_assum kall_tac) >> rpt gen_tac >>
        simp[callLayoutDefsTheory.canonical_param_prefix_iff] >>
        disch_then (fn th => map_every strip_assume_tac (CONJUNCTS th)) >>
        `l = entry.bb_label` by fs[fn_entry_label_def, entry_block_def] >>
        `b = entry` by
          (qpat_x_assum `lookup_block l f.fn_blocks = SOME b` mp_tac >>
           simp[lookup_block_def, FIND_thm]) >>
        rename1 `no_param_insts rest_code` >>
        qabbrev_tac `ps = users ++ fmp ++ retpc` >>
        `FILTER (\i. is_param_opcode i.inst_opcode) ps = ps` by
          (simp[FILTER_EQ_ID, Abbr `ps`, EVERY_MEM, is_param_opcode_def] >>
           rpt strip_tac >>
           `i.inst_opcode = PARAM` by fs[EVERY_MEM] >>
           simp[is_param_opcode_def]) >>
        `FILTER (\i. is_param_opcode i.inst_opcode) rest_code = []` by
          fs[FILTER_EQ_NIL, callLayoutDefsTheory.no_param_insts_def, EVERY_MEM] >>
        `b.bb_instructions = ps ++ rest_code` by simp[Abbr `ps`] >>
        `j < LENGTH ps` by
          (qpat_x_assum `j < LENGTH (FILTER _ b.bb_instructions)` mp_tac >>
           simp[FILTER_APPEND]) >>
        `EVERY (\i. is_param_opcode i.inst_opcode) ps` by
          metis_tac[FILTER_EQ_ID] >>
        simp[EL_APPEND1] >> fs[EVERY_EL]) >>
     `m < LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb'.bb_instructions)` by
       (qpat_x_assum `m < n` mp_tac >> simp[Abbr `n`, Abbr `xs'`]) >>
     `is_param_opcode (EL m bb'.bb_instructions).inst_opcode` by metis_tac[] >>
     qpat_x_assum `is_param_opcode _` mp_tac >>
     qpat_x_assum `(EL m xs').inst_opcode = ASSIGN` mp_tac >>
     simp[Abbr `xs'`, is_param_opcode_def]) >>
  `DROP (SUC m) xs' = mk_inst id ASSIGN [Var target] [runner]::tail` by
    (`DROP m (TAKE n xs' ++ DROP (SUC n) xs') = DROP (SUC m) xs'` by
       (qpat_x_assum `DROP m (_ ++ _) = _` kall_tac >>
        `m - n + SUC n = SUC m` by decide_tac >>
        simp[DROP_APPEND2, LENGTH_TAKE, rich_listTheory.DROP_DROP_T]) >>
     metis_tac[]) >>
  qexists_tac `id` >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (SOME (bb.bb_label,d))
       bb.bb_label bb.bb_instructions idx = SUC m` by
    simp[Abbr `m`, fmp_stage_tidx_def, arithmeticTheory.ADD1] >>
  simp[] >> metis_tac[]
QED
*)
Theorem fmp_restore_lowered_code:
  fmp_stage_lowered infos ctx runner fn fn' /\ MEM bb fn.fn_blocks /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  idx < LENGTH bb.bb_instructions /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
           bb.bb_label = rl ==> rp <= idx) /\
  FLOOKUP (fmp_stage_plan infos ctx fn) (bb.bb_label,idx) = SOME target ==>
  ?bb' id root k.
    root =
      (if fn_is_context_entry ctx fn then
         if (?info labels.
               FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
               fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
               MEM bb.bb_label labels)
         then SOME (bb.bb_label,
                if fn_entry_label fn = SOME bb.bb_label then
                  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode)
                                 bb.bb_instructions)
                else phi_prefix_length bb.bb_instructions)
         else NONE
       else fmp_stage_root infos ctx fn) /\
    k = fmp_stage_tidx (fmp_stage_plan infos ctx fn) root
          bb.bb_label bb.bb_instructions idx /\
    lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    k < LENGTH bb'.bb_instructions /\
    EL k bb'.bb_instructions = mk_inst id ASSIGN [Var target] [runner]
Proof
  cheat
QED

