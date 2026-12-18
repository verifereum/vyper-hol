Theory extendRestoreEntryUse
Ancestors
  extendRestoreWindowFrame functionInlinerDecodeWindow functionInlinerRestoreDiscipline
  functionInlinerRestoreContract loweringCallBudgetHistory extendRestoreGeometry
  venomWf venomInst venomExecProofs venomFnInstsProofs list pred_set relation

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
