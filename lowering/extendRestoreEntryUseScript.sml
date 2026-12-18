Theory extendRestoreEntryUse
Ancestors
  extendRestoreWindowFrame functionInlinerDecodeWindow functionInlinerRestoreDiscipline
  functionInlinerRestoreContract loweringCallBudgetHistory extendRestoreGeometry
  compileEnv loweringShapeDefs loweringStateRelDefs
  venomWf venomInst venomExecProofs venomFnInstsProofs list rich_list pred_set relation

Overload emitted_cfg_edge =
  ``\blocks src dst. ?bb. MEM bb blocks /\ bb.bb_label = src /\
     MEM dst (extend_window_targets (LAST bb.bb_instructions))``

Theorem emitted_cfg_path_extend:
  cs_extends a b /\ RTC (emitted_cfg_edge a.cs_blocks) src dst ==>
  RTC (emitted_cfg_edge b.cs_blocks) src dst
Proof
  rw[cs_extends_def] >>
  irule RTC_MONOTONE >> goal_assum (drule_at Any) >>
  simp[MEM_APPEND] >> metis_tac[]
QED

Theorem emitted_cfg_path_new_block:
  new_block next a = (closed,b) /\ RTC (emitted_cfg_edge a.cs_blocks) entry src /\
  (src = a.cs_current_bb /\ MEM next (extend_window_targets (LAST a.cs_current_insts)) \/
   ?bb. MEM bb a.cs_blocks /\ bb.bb_label = src /\
        MEM next (extend_window_targets (LAST bb.bb_instructions))) ==>
  RTC (emitted_cfg_edge b.cs_blocks) entry next
Proof
  strip_tac >>
  `RTC (emitted_cfg_edge b.cs_blocks) entry src` by
    metis_tac[cs_extends_new_block, emitted_cfg_path_extend] >>
  `emitted_cfg_edge b.cs_blocks src next` by
    (gvs[new_block_def] >>
     FIRST [qexists_tac `bb` >> simp[] >> NO_TAC,
            qexists_tac `<| bb_label := a.cs_current_bb;
                            bb_instructions := a.cs_current_insts |>` >> simp[]]) >>
  irule (cj 2 RTC_RULES_RIGHT1) >> qexists_tac `src` >> simp[] >> metis_tac[]
QED

Theorem extend_entry_unwritten_from_prefix:
  ALL_DISTINCT (fn_labels fn) /\ EVERY bb_well_formed fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks /\
    EVERY (\inst. ~MEM v inst.inst_outputs) bb.bb_instructions) prior /\
  RTC (emitted_cfg_edge prior) entry opening.bb_label /\
  MEM opening fn.fn_blocks /\ hi < LENGTH opening.bb_instructions /\
  inl_restore_unwritten_interval opening v 0 hi ==>
  RTC (inl_restore_unwritten_edge fn v) (entry,0) (opening.bb_label,hi)
Proof
  strip_tac >>
  `RTC (inl_restore_unwritten_jump fn v) (entry,0) (opening.bb_label,0)` by
    (qpat_x_assum `RTC _ entry opening.bb_label` mp_tac >>
     qspec_tac (`opening.bb_label`,`lbl`) >>
     ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> conj_tac >- simp[] >>
     rpt gen_tac >> strip_tac >>
     rename1 `bb.bb_label = src` >>
     `MEM bb fn.fn_blocks /\ bb_well_formed bb /\
      EVERY (\inst. ~MEM v inst.inst_outputs) bb.bb_instructions` by
       (qpat_assum `EVERY _ prior` (mp_tac o SIMP_RULE std_ss [EVERY_MEM]) >>
        disch_then (qspec_then `bb` mp_tac) >>
        asm_simp_tac std_ss [GSYM EVERY_MEM] >>
        metis_tac[EVERY_MEM]) >>
     `lookup_block src fn.fn_blocks = SOME bb` by
       metis_tac[MEM_lookup_block, fn_labels_def] >>
     `inl_restore_unwritten_jump fn v (src,0) (lbl,0)` by
       (simp[inl_restore_unwritten_jump_def] >>
        fs[inl_restore_unwritten_interval_def, bb_well_formed_def, EVERY_MEM, EL_MEM] >>
        Cases_on `bb.bb_instructions` >> fs[]) >>
     metis_tac[RTC_RULES_RIGHT1]) >>
  drule_all inl_restore_unwritten_jumps_path >> strip_tac >>
  `lookup_block opening.bb_label fn.fn_blocks = SOME opening /\ bb_well_formed opening` by
    metis_tac[EVERY_MEM, MEM_lookup_block, fn_labels_def] >>
  drule_all inl_restore_unwritten_interval_path >>
  metis_tac[RTC_TRANSITIVE, transitive_def]
QED

Theorem extend_entry_unwritten_from_compile_prefix:
  cs_extends ready final /\ shape_base_state ready /\ ~not_fresh_at ready v /\
  fn.fn_blocks = all_blocks final /\
  ALL_DISTINCT (fn_labels fn) /\ EVERY bb_well_formed fn.fn_blocks /\
  MEM opening fn.fn_blocks /\ SUC a < LENGTH opening.bb_instructions /\
  TAKE a opening.bb_instructions = ready.cs_current_insts /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\ v <> root /\
  RTC (emitted_cfg_edge ready.cs_blocks) entry opening.bb_label ==>
  RTC (inl_restore_unwritten_edge fn v) (entry,0) (opening.bb_label,SUC a)
Proof
  strip_tac >>
  `!inst. MEM inst (state_insts ready) ==> ~MEM v inst.inst_outputs` by
    (fs[shape_base_state_def] >> metis_tac[]) >>
  irule extend_entry_unwritten_from_prefix >> asm_rewrite_tac[] >> conj_tac
  >- (qexists_tac `ready.cs_blocks` >> asm_rewrite_tac[] >>
      simp_tac std_ss [Once EVERY_MEM] >> gen_tac >> disch_tac >>
      (conj_tac
      >- (fs[cs_extends_def, all_blocks_def, MEM_APPEND] >> metis_tac[])) >>
      simp_tac std_ss [EVERY_MEM] >> gen_tac >> disch_tac >>
      qpat_x_assum `!inst. MEM inst (state_insts ready) ==> _` irule >>
      simp[state_insts_def, all_blocks_def, MEM_FLAT, MEM_MAP] >>
      disj1_tac >> qexists_tac `bb.bb_instructions` >> simp[] >> metis_tac[]) >>
  simp[inl_restore_unwritten_interval_def] >>
  gen_tac >> disch_tac >> Cases_on `k = a` >> simp[] >>
  `k < a` by decide_tac >>
  qpat_x_assum `!inst. MEM inst (state_insts ready) ==> _` irule >>
  simp[state_insts_def, all_blocks_def, MEM_FLAT, MEM_MAP] >>
  disj2_tac >>
  PURE_REWRITE_TAC [GSYM (Q.ASSUME `TAKE a opening.bb_instructions = ready.cs_current_insts`),
                    MEM_EL] >>
  qexists_tac `k` >> simp[LENGTH_TAKE, EL_TAKE]
QED

Theorem extend_window_entry_redefined:
  wf_function fn /\ fn_defs_reach_uses fn /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      fn.fn_blocks /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  fn_entry_label fn = SOME entry /\
  (!v. v IN pointer_derived_vars fn {root} /\ v <> root ==>
    RTC (inl_restore_unwritten_edge fn v) (entry,0) (opening.bb_label,SUC a)) ==>
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root})
Proof
  strip_tac >>
  `inl_restore_redefined_before_use fn closing r {root}` by
    metis_tac[extend_window_root_redefined] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all extend_window_cursor_entry >> strip_tac >>
  `inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root} DELETE root)`
    suffices_by
    (PURE_REWRITE_TAC [inl_restore_redefined_before_use_def, IN_DELETE] >>
     strip_tac >> rpt gen_tac >>
     strip_tac >> Cases_on `v = root`
     >- (qpat_x_assum `v = root` SUBST_ALL_TAC >>
         qpat_x_assum `inl_restore_redefined_before_use _ _ _ {_}` mp_tac >>
         PURE_REWRITE_TAC [inl_restore_redefined_before_use_def, IN_SING] >>
         disch_then (qspecl_then [`root`,`lbl`,`k`,`bb`,`inst`] mp_tac) >>
         asm_rewrite_tac[]) >>
     first_x_assum (qspecl_then [`v`,`lbl`,`k`,`bb`,`inst`] mp_tac) >>
     asm_rewrite_tac[]) >>
  irule extend_copy_redefined_from_entry >>
  qexistsl_tac [`(opening.bb_label,SUC a)`,
                `extend_window_cursor fn opening a mids closing r`] >>
  asm_rewrite_tac [IN_DELETE] >> conj_tac
  >| [ALL_TAC, metis_tac[]] >>
  rpt gen_tac >> strip_tac >> rename1 `get_instruction bb k = SOME inst` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `k < LENGTH bb.bb_instructions /\ inst = EL k bb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
     qexists_tac `bb.bb_instructions` >> simp[EL_MEM] >> metis_tac[]) >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
   a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
   EVERY (\bb. MEM bb fn.fn_blocks) mids` by fs[extend_restore_ok_def] >>
  `inst = EL r closing.bb_instructions \/
   MEM inst (inl_restore_interior opening a mids closing r)` by
    (qpat_x_assum `inl_restore_confined _ _ _ _ _ _` mp_tac >>
     simp[inl_restore_confined_def] >> metis_tac[]) >>
  (conj_tac
  >- (simp_tac std_ss [pairTheory.UNCURRY_DEF] >>
      qexists_tac `bb` >> asm_rewrite_tac[] >>
      metis_tac[inl_restore_interior_position, inl_restore_same_position])) >>
  `inst.inst_opcode <> PHI` by
    (fs[extend_restore_ok_def, inl_restore_interior_def, LET_THM, EVERY_MEM] >>
     metis_tac[]) >>
  strip_tac >>
  `RTC (inl_restore_unwritten_edge fn v) (entry,0) (lbl,k)` by
    metis_tac[RTC_TRANSITIVE, transitive_def] >>
  metis_tac[inl_restore_entry_unwritten_no_read]
QED
