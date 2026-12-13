Theory functionInlinerRestoreDiscipline
Ancestors
  loweringCallBudgetHistory pointerConfinedDefs pointerConfinedProps
  functionInlinerOrigin functionInlinerSiteShape o1LowerDloadClosure
  functionInlinerDefs venomInst venomState list rich_list pred_set relation

Definition inl_restore_interior_def:
  inl_restore_interior opening a mids closing r =
    if opening = closing then
      TAKE (r - SUC a) (DROP (SUC a) opening.bb_instructions)
    else
      DROP (SUC a) opening.bb_instructions ++
      FLAT (MAP (\bb. bb.bb_instructions) mids) ++
      TAKE r closing.bb_instructions
End

Definition inl_restore_confined_def:
  inl_restore_confined fn opening a mids closing r <=>
    ?v. (EL a opening.bb_instructions).inst_outputs = [v] /\
        !i w. MEM i (fn_insts fn) /\
              w IN pointer_derived_vars fn {v} /\ MEM (Var w) i.inst_operands ==>
              i = EL r closing.bb_instructions \/
              MEM i (inl_restore_interior opening a mids closing r)
End

Definition inl_restore_unwritten_edge_def:
  inl_restore_unwritten_edge fn v (lbl,k) next <=>
    ?bb inst. lookup_block lbl fn.fn_blocks = SOME bb /\
      get_instruction bb k = SOME inst /\ ~MEM v inst.inst_outputs /\
      (if is_terminator inst.inst_opcode then
         ?dst. MEM dst (extend_window_targets inst) /\ next = (dst,0)
       else next = (lbl,SUC k))
End

Definition inl_restore_redefined_before_use_def:
  inl_restore_redefined_before_use fn closing r roots <=>
    !v lbl k bb inst. v IN roots /\
      RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) (lbl,k) /\
      lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME inst ==>
      ~MEM (Var v) inst.inst_operands
End

Definition inl_restore_discipline_def:
  inl_restore_discipline fn <=>
    !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
        (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
      ?opening a mids v.
        extend_restore_ok fn.fn_blocks opening a mids closing r /\
        inl_restore_confined fn opening a mids closing r /\
        (EL a opening.bb_instructions).inst_outputs = [v] /\
        inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v})
End

Theorem inl_restore_discipline_no_setfmp:
  EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts fn) ==>
  inl_restore_discipline fn
Proof
  simp[EVERY_MEM, inl_restore_discipline_def, unitLabelMapIdentityTheory.fn_insts_MEM] >>
  metis_tac[EL_MEM]
QED

Theorem inl_restore_excludes_external_uses:
  inl_restore_confined fn opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  MEM i (fn_insts fn) /\ i <> EL r closing.bb_instructions /\
  ~MEM i (inl_restore_interior opening a mids closing r) /\
  MEM (Var w) i.inst_operands ==>
  w NOTIN pointer_derived_vars fn {v}
Proof
  rw[inl_restore_confined_def] >>
  CCONTR_TAC >>
  first_x_assum (qspecl_then [`i`, `w`] mp_tac) >>
  gvs[]
QED

Theorem inl_restore_interior_rewrite:
  !insts k.
    EVERY (\i. ~is_param_opcode i.inst_opcode /\
                i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) insts ==>
    rewrite_inline_insts args outs ret_label insts k = (insts,k)
Proof
  Induct >> simp[rewrite_inline_insts_def, rewrite_inline_inst_def]
QED

Theorem inl_restore_clone_labels[local]:
  !ops. MAP THE (FILTER IS_SOME (MAP get_label (MAP (clone_operand p ls) ops))) =
    MAP (\l. if MEM l ls then STRCAT p l else l)
      (MAP THE (FILTER IS_SOME (MAP get_label ops)))
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[clone_operand_def, get_label_def] >>
  Cases_on `MEM s ls` >> fs[get_label_def]
QED

Theorem inl_restore_clone_targets:
  extend_window_targets (clone_instruction p ls inst) =
  MAP (\l. if MEM l ls then STRCAT p l else l) (extend_window_targets inst)
Proof
  Cases_on `inst.inst_opcode` >>
  simp[extend_window_targets_def, clone_instruction_def, get_successors_def,
       is_terminator_def, GSYM MAP_DROP, inl_restore_clone_labels]
QED

Theorem inl_restore_clone_block_inj[local]:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) bbs) /\ MEM bb bbs /\ MEM cc bbs ==>
  (clone_basic_block p ls bb = clone_basic_block p ls cc <=> bb = cc)
Proof
  simp[clone_basic_block_def] >> rpt strip_tac >> eq_tac >> simp[] >>
  qpat_assum `ALL_DISTINCT _` (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
  fs[MEM_EL, EL_MAP, stringTheory.STRCAT_11] >> metis_tac[]
QED

Theorem inl_restore_clone_targets_closed[local]:
  EVERY (\l. MEM l ls) (extend_window_targets i) ==>
  !p. extend_window_targets (clone_instruction p ls i) =
    MAP (STRCAT p) (extend_window_targets i)
Proof
  rw[inl_restore_clone_targets] >> irule MAP_CONG >> fs[EVERY_MEM]
QED

Theorem inl_restore_clone_target_set[local]:
  EVERY (\l. MEM l ls) (extend_window_targets i) ==>
  EVERY (\l. l IN IMAGE (STRCAT p) targets)
        (extend_window_targets (clone_instruction p ls i)) =
  EVERY (\l. l IN targets) (extend_window_targets i)
Proof
  strip_tac >> drule_then (qspec_then `p` SUBST1_TAC) inl_restore_clone_targets_closed >>
  simp[EVERY_MAP, EVERY_MEM, MEM_MAP, IN_IMAGE, PULL_EXISTS, stringTheory.STRCAT_11] >>
  metis_tac[stringTheory.STRCAT_11]
QED

Theorem inl_restore_clone_target_avoid[local]:
  EVERY (\l. MEM l ls) (extend_window_targets i) ==>
  EVERY (\l. l NOTIN IMAGE (STRCAT p) targets)
        (extend_window_targets (clone_instruction p ls i)) =
  EVERY (\l. l NOTIN targets) (extend_window_targets i)
Proof
  strip_tac >> drule_then (qspec_then `p` SUBST1_TAC) inl_restore_clone_targets_closed >>
  simp[EVERY_MAP, EVERY_MEM, MEM_MAP, IN_IMAGE, PULL_EXISTS, stringTheory.STRCAT_11] >>
  metis_tac[stringTheory.STRCAT_11]
QED

Theorem inl_restore_clone_block_fields[local]:
  (clone_basic_block p ls bb).bb_instructions =
    MAP (clone_instruction p ls) bb.bb_instructions /\
  (clone_basic_block p ls bb).bb_label = STRCAT p bb.bb_label
Proof
  simp[clone_basic_block_def]
QED

Theorem inl_restore_clone_window:
  extend_restore_ok bbs opening a mids closing r /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) bbs) /\
  EVERY (\bb. EVERY (\i. EVERY (\l. MEM l ls) (extend_window_targets i))
    bb.bb_instructions) bbs ==>
  extend_restore_ok (MAP (clone_basic_block p ls) bbs)
    (clone_basic_block p ls opening) a (MAP (clone_basic_block p ls) mids)
    (clone_basic_block p ls closing) r
Proof
  strip_tac >>
  qabbrev_tac `cb = clone_basic_block p ls` >>
  qabbrev_tac `ci = clone_instruction p ls` >>
  `!bb. (cb bb).bb_instructions = MAP ci bb.bb_instructions /\
        (cb bb).bb_label = STRCAT p bb.bb_label` by
    simp[Abbr `cb`, Abbr `ci`, inl_restore_clone_block_fields] >>
  `MEM opening bbs /\ MEM closing bbs /\ EVERY (\bb. MEM bb bbs) mids` by
    fs[extend_restore_ok_def] >>
  `bbs <> [] /\ MEM (HD bbs) bbs` by (Cases_on `bbs` >> fs[]) >>
  `!bb cc. MEM bb bbs /\ MEM cc bbs ==> (cb bb = cb cc <=> bb = cc)` by
    metis_tac[inl_restore_clone_block_inj, markerTheory.Abbrev_def] >>
  `!bb. MEM bb bbs ==> (MEM (cb bb) (MAP cb mids) <=> MEM bb mids)` by
    (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!bb. MEM bb bbs ==>
     (MEM (cb bb) (MAP cb (opening::mids)) <=> MEM bb (opening::mids))` by
    simp[] >>
  qabbrev_tac `targets = closing.bb_label INSERT set (MAP (\bb. bb.bb_label) mids)` >>
  `(cb closing).bb_label INSERT set (MAP (\bb. bb.bb_label) (MAP cb mids)) =
     IMAGE (STRCAT p) targets` by
    simp[Abbr `targets`, LIST_TO_SET_MAP, IMAGE_IMAGE, combinTheory.o_DEF] >>
  `FLAT (MAP (\bb. bb.bb_instructions) (MAP cb mids)) =
   MAP ci (FLAT (MAP (\bb. bb.bb_instructions) mids))` by
    simp[MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT] >>
  `!i. (ci i).inst_opcode = i.inst_opcode /\
       (ci i).inst_outputs = MAP (\v. STRCAT p v) i.inst_outputs /\
       (ci i).inst_operands = MAP (clone_operand p ls) i.inst_operands` by
    simp[Abbr `ci`, clone_instruction_def, ETA_THM] >>
  `!bb i. MEM bb bbs /\ MEM i bb.bb_instructions ==>
       EVERY (\l. l IN IMAGE (STRCAT p) targets) (extend_window_targets (ci i)) =
       EVERY (\l. l IN targets) (extend_window_targets i)` by
    (rpt strip_tac >> simp_tac bool_ss [Abbr `ci`] >> irule inl_restore_clone_target_set >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!bb i. MEM bb bbs /\ MEM i bb.bb_instructions ==>
       EVERY (\l. l NOTIN IMAGE (STRCAT p) targets) (extend_window_targets (ci i)) =
       EVERY (\l. l NOTIN targets) (extend_window_targets i)` by
    (rpt strip_tac >> simp_tac bool_ss [Abbr `ci`] >> irule inl_restore_clone_target_avoid >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!bb. MEM bb bbs ==> MEM (cb bb) (MAP cb bbs)` by
    metis_tac[MEM_MAP_f] >>
  `!bs. EVERY (\bb. MEM bb bbs) bs ==> EVERY (\bb. MEM (cb bb) (MAP cb bbs)) bs` by
    simp[EVERY_MEM] >>
  qpat_x_assum `extend_restore_ok bbs _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [extend_restore_ok_def, LET_THM]) >>
  REWRITE_TAC [extend_restore_ok_def, LET_THM] >>
  simp_tac bool_ss [LET_THM] >>
  asm_simp_tac bool_ss [EVERY_MAP, LENGTH_MAP, EL_MAP, GSYM MAP_TAKE,
    GSYM MAP_DROP, GSYM MAP_APPEND, MAP_HD, MAP_EQ_NIL, MEM,
    clone_operand_def, listTheory.MAP, stringTheory.STRCAT_11] >>
  Cases_on `opening = closing` >>
  asm_simp_tac bool_ss [EVERY_MAP, GSYM MAP_APPEND, clone_operand_def, MAP,
     stringTheory.STRCAT_11]
  >- (qpat_x_assum `if opening = closing then _ else _` mp_tac >>
      qpat_x_assum `EVERY _ (if _ then _ else TAKE _ _)` mp_tac >>
      qpat_x_assum `EVERY _ (if _ then _ else _ ++ _)` mp_tac >>
      simp[MEM_MAP, stringTheory.STRCAT_11]) >>
  simp_tac bool_ss [CONS_11, MEM_MAP, stringTheory.STRCAT_11] >>
  qpat_x_assum `if opening = closing then _ else _` mp_tac >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  qpat_x_assum `EVERY _ (if _ then _ else TAKE _ _)` mp_tac >>
  qpat_x_assum `EVERY _ (if _ then _ else _ ++ _)` mp_tac >>
  asm_simp_tac bool_ss [MEM] >> ntac 2 (disch_then assume_tac) >>
  asm_simp_tac bool_ss [] >>
  rpt conj_tac
  >- simp[IN_IMAGE, stringTheory.STRCAT_11]
  >- (qpat_x_assum `~MEM (HD bbs) (closing::mids)` mp_tac >> simp[])
  >- (qpat_x_assum `~MEM (HD bbs) (closing::mids)` mp_tac >> simp[])
  >- (fs[EVERY_MEM] >> rpt strip_tac >> metis_tac[MEM_DROP_IMP])
  >- (fs[EVERY_MEM] >> rpt strip_tac >> metis_tac[])
  >- (fs[EVERY_MEM] >> rpt strip_tac >> metis_tac[MEM_TAKE])
  >- (rpt strip_tac >> gvs[EVERY_MAP, EVERY_MEM, MEM_MAP] >> metis_tac[])
QED

Theorem inl_restore_clone_derived_subset:
  pointer_derived_vars (clone_function p fn) {STRCAT p v} SUBSET
    IMAGE (STRCAT p) (pointer_derived_vars fn {v})
Proof
  irule pointer_derived_vars_least >> conj_tac
  >- (rpt strip_tac >>
      drule clone_function_inst_origin >> strip_tac >>
      gvs[inline_da_clone_operand_var, clone_instruction_def, IN_IMAGE, MEM_MAP,
          stringTheory.STRCAT_11] >>
      metis_tac[pointer_derived_vars_forward, FINITE_INSERT, FINITE_EMPTY]) >>
  simp[IN_IMAGE] >>
  metis_tac[roots_in_pointer_derived_vars, FINITE_INSERT, FINITE_EMPTY, IN_SING]
QED

Theorem inl_restore_clone_interior[local]:
  a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
  MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  ALL_DISTINCT (fn_labels fn) ==>
  inl_restore_interior
    (clone_basic_block p (fn_labels fn) opening) a
    (MAP (clone_basic_block p (fn_labels fn)) mids)
    (clone_basic_block p (fn_labels fn) closing) r =
  MAP (clone_instruction p (fn_labels fn))
    (inl_restore_interior opening a mids closing r)
Proof
  strip_tac >>
  `(clone_basic_block p (fn_labels fn) opening =
    clone_basic_block p (fn_labels fn) closing) <=> (opening = closing)` by
    metis_tac[inl_restore_clone_block_inj, fn_labels_def] >>
  qabbrev_tac `ci = clone_instruction p (fn_labels fn)` >>
  qabbrev_tac `cb = clone_basic_block p (fn_labels fn)` >>
  `!b. (cb b).bb_instructions = MAP ci b.bb_instructions` by
    simp[Abbr `ci`, Abbr `cb`, inl_restore_clone_block_fields] >>
  `FLAT (MAP (\bb. bb.bb_instructions) (MAP cb mids)) =
    MAP ci (FLAT (MAP (\bb. bb.bb_instructions) mids))` by
    simp[MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT] >>
  Cases_on `opening = closing` >>
  asm_rewrite_tac[inl_restore_interior_def] >>
  asm_simp_tac bool_ss [GSYM MAP_APPEND, GSYM MAP_TAKE, GSYM MAP_DROP]
QED

Theorem inl_restore_clone_confined:
  inl_restore_confined fn opening a mids closing r /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  ALL_DISTINCT (fn_labels fn) ==>
  inl_restore_confined (clone_function p fn)
    (clone_basic_block p (fn_labels fn) opening) a
    (MAP (clone_basic_block p (fn_labels fn)) mids)
    (clone_basic_block p (fn_labels fn) closing) r
Proof
  strip_tac >>
  `a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
   MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks` by
    fs[extend_restore_ok_def] >>
  `inl_restore_interior
      (clone_basic_block p (fn_labels fn) opening) a
      (MAP (clone_basic_block p (fn_labels fn)) mids)
      (clone_basic_block p (fn_labels fn) closing) r =
    MAP (clone_instruction p (fn_labels fn))
      (inl_restore_interior opening a mids closing r)` by
    (irule inl_restore_clone_interior >> simp[]) >>
  qpat_x_assum `inl_restore_confined _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_restore_confined_def]) >>
  simp[inl_restore_confined_def, inl_restore_clone_block_fields, EL_MAP,
       clone_instruction_def] >>
  rpt strip_tac >>
  drule clone_function_inst_origin >> strip_tac >>
  `w IN IMAGE (STRCAT p) (pointer_derived_vars fn {v})` by
    metis_tac[inl_restore_clone_derived_subset, SUBSET_DEF] >>
  gvs[IN_IMAGE, inline_da_clone_operand_var, clone_instruction_def,
      stringTheory.STRCAT_11] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  simp[MEM_MAP, clone_instruction_def] >> metis_tac[]
QED
