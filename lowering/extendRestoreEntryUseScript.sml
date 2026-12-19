Theory extendRestoreEntryUse
Ancestors
  venomInstructionPositionProps
  extendRestoreCopyAssignment extendRestoreWindowFrame functionInlinerDecodeWindow functionInlinerRestoreDiscipline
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
      metis_tac[inl_restore_interior_position, fn_inst_ids_distinct_position_unique, wf_function_def])) >>
  `inst.inst_opcode <> PHI` by
    (fs[extend_restore_ok_def, inl_restore_interior_def, LET_THM, EVERY_MEM] >>
     metis_tac[]) >>
  strip_tac >>
  `RTC (inl_restore_unwritten_edge fn v) (entry,0) (lbl,k)` by
    metis_tac[RTC_TRANSITIVE, transitive_def] >>
  metis_tac[inl_restore_entry_unwritten_no_read]
QED

Triviality extend_window_get_instruction:
  get_instruction bb k = SOME inst <=>
  k < LENGTH bb.bb_instructions /\ inst = EL k bb.bb_instructions
Proof
  simp[get_instruction_def] >> metis_tac[]
QED

(* This certificate is local to the window, including when the opening
   block has no path from the function entry. *)
Triviality extend_window_assignment_redefined:
  ALL_DISTINCT (fn_labels fn) /\ fn_inst_ids_distinct fn /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  inl_restore_confined fn opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  (!v. v IN pointer_derived_vars fn {root} ==>
       ~available (opening.bb_label,a) v) /\
  (!p q v.
    (p = (opening.bb_label,a) \/
     extend_window_cursor fn opening a mids closing r p) /\
    extend_window_cursor fn opening a mids closing r q /\
    inl_restore_unwritten_edge fn v p q /\ available q v ==>
    available p v) /\
  (!lbl k bb inst v.
    extend_window_cursor fn opening a mids closing r (lbl,k) /\
    lookup_block lbl fn.fn_blocks = SOME bb /\
    get_instruction bb k = SOME inst /\
    MEM (Var v) inst.inst_operands ==> available (lbl,k) v) ==>
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root})
Proof
  strip_tac >>
  drule_all extend_window_cursor_entry >> strip_tac >>
  rewrite_tac[inl_restore_redefined_before_use_def] >>
  rpt gen_tac >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `k < LENGTH bb.bb_instructions /\ inst = EL k bb.bb_instructions` by
    metis_tac[extend_window_get_instruction] >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
     qexists_tac `bb.bb_instructions` >> simp[EL_MEM] >> metis_tac[]) >>
  strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
   a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
   EVERY (\bb. MEM bb fn.fn_blocks) mids` by
    (qpat_assum `extend_restore_ok _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [extend_restore_ok_def]) >>
     asm_rewrite_tac[]) >>
  `inst = EL r closing.bb_instructions \/
   MEM inst (inl_restore_interior opening a mids closing r)` by
    (qpat_assum `inl_restore_confined _ _ _ _ _ _` mp_tac >>
     simp_tac std_ss [inl_restore_confined_def] >> metis_tac[listTheory.CONS_11]) >>
  `extend_window_cursor fn opening a mids closing r (lbl,k)` by
    (simp_tac std_ss [pairTheory.UNCURRY_DEF] >>
     qexists_tac `bb` >> asm_rewrite_tac[] >>
     metis_tac[inl_restore_interior_position_ids, fn_inst_ids_distinct_position_unique]) >>
  `!p. RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) p ==>
       extend_window_cursor fn opening a mids closing r p ==>
       ~available p v` suffices_by metis_tac[] >>
  ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> conj_tac
  >- asm_rewrite_tac[] >>
  rpt gen_tac >> strip_tac >>
  rename1 `inl_restore_unwritten_edge fn v p q` >>
  Cases_on `extend_window_cursor fn opening a mids closing r p` >>
  metis_tac[]
QED

Triviality extend_window_assignment_position:
  ~MEM opening mids /\ ~MEM closing mids /\ (opening = closing ==> a < r) /\
  k < LENGTH bb.bb_instructions /\
  (bb = opening /\ k = a \/ inl_restore_inside opening a mids closing r bb k \/
   bb = closing /\ k = r) ==>
  (bb = opening \/ MEM bb mids \/ bb = closing) /\
  (if bb = opening then a else 0) <= k /\
  k < (if bb = closing then SUC r else LENGTH bb.bb_instructions)
Proof
  Cases_on `opening = closing` >>
  simp[inl_restore_inside_def] >> rpt strip_tac >>
  Cases_on `bb = opening` >> Cases_on `bb = closing` >> gvs[] >> decide_tac
QED

Triviality extend_window_assignment_jump:
  ~MEM opening mids /\ ~MEM closing mids /\ (opening = closing ==> a < r) /\
  p < LENGTH src.bb_instructions /\
  inl_restore_inside opening a mids closing r src p /\
  (inl_restore_inside opening a mids closing r dst 0 \/
   dst = closing /\ r = 0) /\
  MEM dst.bb_label (extend_window_targets (EL p src.bb_instructions)) /\
  ~MEM v (EL p src.bb_instructions).inst_outputs /\
  extend_copy_assigned_at
    (if dst = opening then input else labels dst.bb_label)
    (if dst = opening then a else 0) dst.bb_instructions 0 v /\
  (!bb. bb = opening \/ MEM bb mids \/ bb = closing ==>
    extend_copy_block_assignment labels
      (if bb = opening then input else labels bb.bb_label)
      (if bb = opening then a else 0)
      (if bb = closing then SUC r else LENGTH bb.bb_instructions) bb) ==>
  extend_copy_assigned_at
    (if src = opening then input else labels src.bb_label)
    (if src = opening then a else 0) src.bb_instructions p v
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  `dst <> opening` by
    (strip_tac >> gvs[inl_restore_inside_def] >>
     Cases_on `opening = closing` >> gvs[] >> decide_tac) >>
  `labels dst.bb_label v` by fs[extend_copy_assigned_at_def] >>
  `(src = opening \/ MEM src mids \/ src = closing) /\
   (if src = opening then a else 0) <= p /\
   p < (if src = closing then SUC r else LENGTH src.bb_instructions)` by
    (match_mp_tac (Q.INST [`opening` |-> `opening`, `a` |-> `a`,
       `mids` |-> `mids`, `closing` |-> `closing`, `r` |-> `r`]
       extend_window_assignment_position) >> metis_tac[]) >>
  qpat_x_assum `!bb. _ ==> extend_copy_block_assignment _ _ _ _ bb`
    (qspec_then `src` mp_tac) >>
  simp_tac (srw_ss()) [extend_copy_block_assignment_def] >> asm_rewrite_tac[] >>
  disch_then (qspec_then `p` mp_tac) >> simp[] >>
  metis_tac[extend_copy_assigned_at_next]
QED

Theorem extend_window_local_assignment_redefined:
  ALL_DISTINCT (fn_labels fn) /\ fn_inst_ids_distinct fn /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  inl_restore_confined fn opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  (!v. v IN pointer_derived_vars fn {root} ==> ~input v) /\
  (!bb. bb = opening \/ MEM bb mids \/ bb = closing ==>
    extend_copy_block_assignment labels
      (if bb = opening then input else labels bb.bb_label)
      (if bb = opening then a else 0)
      (if bb = closing then SUC r else LENGTH bb.bb_instructions) bb) ==>
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root})
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`opening` |-> `opening`, `a` |-> `a`, `mids` |-> `mids`,
    `available` |-> `\(lbl,k) v. case lookup_block lbl fn.fn_blocks of
          NONE => F
        | SOME bb =>
            extend_copy_assigned_at
              (if bb = opening then input else labels lbl)
              (if bb = opening then a else 0) bb.bb_instructions k v`]
    extend_window_assignment_redefined) >>
  asm_rewrite_tac[] >>
  drule restore_window_endpoints_outside_mids >> strip_tac >>
  `opening = closing ==> a < r` by
    (strip_tac >> fs[extend_restore_ok_def]) >>
  `a < LENGTH opening.bb_instructions` by fs[extend_restore_ok_def] >>
  `MEM opening fn.fn_blocks` by fs[extend_restore_ok_def] >>
  `(EL a opening.bb_instructions).inst_opcode = DALLOCA` by
    (qpat_assum `extend_restore_ok _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE std_ss [extend_restore_ok_def, LET_THM]) >>
     asm_rewrite_tac[]) >>
  `(EL r closing.bb_instructions).inst_opcode = SETFMP` by
    (qpat_assum `extend_restore_ok _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE std_ss [extend_restore_ok_def, LET_THM]) >>
     asm_rewrite_tac[]) >>
  `lookup_block opening.bb_label fn.fn_blocks = SOME opening` by
    metis_tac[MEM_lookup_block, fn_labels_def] >>
  simp_tac (srw_ss()) [pairTheory.UNCURRY] >>
  conj_tac
  >- (simp[extend_copy_assigned_at_def] >> rpt strip_tac >> decide_tac) >>
  conj_tac
  >- (rpt gen_tac >> PairCases_on `p` >> PairCases_on `q` >>
      simp_tac std_ss [pairTheory.UNCURRY, inl_restore_unwritten_edge_def] >>
      strip_tac >>
      rename1 `lookup_block p0 fn.fn_blocks = SOME pb` >>
      rename1 `lookup_block q0 fn.fn_blocks = SOME qb` >>
      fs[extend_window_assignment_position] >>
      `p0 = pb.bb_label /\ q0 = qb.bb_label` by metis_tac[lookup_block_label] >>
      `p1 < LENGTH pb.bb_instructions /\ inst = EL p1 pb.bb_instructions` by
        metis_tac[extend_window_get_instruction] >>
      Cases_on `is_terminator inst.inst_opcode` >>
      gvs[is_terminator_def, extend_copy_assigned_at_suc] >>
      irule extend_window_assignment_jump >> asm_rewrite_tac[] >>
      goal_assum (drule_at (Pat `inl_restore_inside _ _ _ _ _ _ p1`)) >>
      goal_assum (drule_at (Pat `MEM _ (extend_window_targets _)`)) >>
      asm_rewrite_tac[] >> simp[inl_restore_inside_def] >>
      metis_tac[inl_restore_inside_def]) >>
  rpt gen_tac >> strip_tac >>
  `lbl = bb.bb_label` by metis_tac[lookup_block_label] >>
  `k < LENGTH bb.bb_instructions /\ inst = EL k bb.bb_instructions` by
    metis_tac[extend_window_get_instruction] >>
  `(bb = opening \/ MEM bb mids \/ bb = closing) /\
   (if bb = opening then a else 0) <= k /\
   k < (if bb = closing then SUC r else LENGTH bb.bb_instructions)` by
    (match_mp_tac (Q.INST [`opening` |-> `opening`, `a` |-> `a`,
       `mids` |-> `mids`, `closing` |-> `closing`, `r` |-> `r`]
       extend_window_assignment_position) >>
     metis_tac[optionTheory.SOME_11]) >>
  qpat_x_assum `!b. _ ==> extend_copy_block_assignment _ _ _ _ b`
    (qspec_then `bb` mp_tac) >>
  simp_tac (srw_ss()) [extend_copy_block_assignment_def] >> asm_rewrite_tac[] >>
  disch_then (qspec_then `k` mp_tac) >> simp[] >> metis_tac[]
QED
