Theory functionInlinerRestoreDiscipline
Ancestors
  venomInstructionPositionProps paramLayout
  extendRestoreGeometry functionInlinerRestoreContract
  loweringCallBudgetHistory pointerConfinedDefs pointerConfinedProps
  functionInlinerOrigin functionInlinerSiteLayout functionInlinerSiteShape
  functionInlinerContract functionInlinerSiteInv o1PassContract
  functionInlinerSitePtr functionInlinerWf o1LowerDloadClosure
  simplifyCfgMergeExec simplifyCfgShapeCore simplifyCfgStaticInterface
  simplifyCfgDefs simplifyCfgDataflow simplifyCfgPhiProps simplifyCfgStruct
  simplifyCfgBypassClosure simplifyCfgBypassDataflow simplifyCfgBypassPrecondition
  simplifyCfgBypassShape
  simplifyCfgShape simplifyCfgMergePaths simplifyCfgMergeAvailability simplifyCfgMergeClosure
  simplifyCfgCollapseSemantics simplifyCfgBypassWrapper simplifyCfgGeneratedSubst
  simplifyCfgRoundSemantics o1ContractSimplifyCfgSrcStatic
  simplifyCfgFixupStatic simplifyCfgFixupSemantics
  functionInlinerSiteReplayExit functionInlinerSiteReachSync
  unitShapeDefs stackPlanTypes decodeAbortDefs functionInlinerDecodeHeadroom
  functionInlinerDefs venomInst venomState venomWf arithmetic list rich_list pred_set relation

Definition extend_decode_window_ok_def:
  extend_decode_window_ok func b0 a mids bk r <=>
    extend_restore_ok func.fn_blocks b0 a mids bk r ==>
    !v. (EL a b0.bb_instructions).inst_outputs = [v] ==>
      let P = pointer_derived_vars func {v} in
      let slices =
        if b0 = bk then [(b0,SUC a,r)]
        else (b0,SUC a,LENGTH b0.bb_instructions)::
             MAP (\bb. (bb,0,LENGTH bb.bb_instructions)) mids ++ [(bk,0,r)]
      in
      EVERY (\(bb,lo,hi).
        let at = \j. EL j bb.bb_instructions in
        let reads = \j. ?x. x IN P /\ MEM (Var x) (at j).inst_operands in
        let barrier = \j.
          ~(pure_decode_opcode (at j).inst_opcode \/
            (at j).inst_opcode = ASSERT \/
            ((at j).inst_opcode = NOP /\ (at j).inst_operands = [] /\
             (at j).inst_outputs = []))
        in
        (!j. lo <= j /\ j < hi /\ (at j).inst_opcode = ASSERT ==>
             ?b. lo <= b /\ b < j /\ barrier b /\
                 !p. b < p /\ p <= j ==> ~reads p) /\
        (!k j. lo <= k /\ k < j /\ j < hi /\
               MEM (at k).inst_opcode [MLOAD; ILOAD; SHA3] /\ reads k /\
               (at j).inst_opcode = ASSERT /\
               (!p. k < p /\ p < j ==> ~barrier p) ==>
           ?len other total fits w.
             j = k + 3 /\
             (at k).inst_opcode = MLOAD /\
             (at k).inst_operands = [Var v] /\
             (at k).inst_outputs = [len] /\
             (at (k + 1)).inst_opcode = ADD /\
             (at (k + 1)).inst_operands = [other; Var len] /\
             (at (k + 1)).inst_outputs = [total] /\
             (at (k + 2)).inst_opcode = LT /\
             (at (k + 2)).inst_operands = [Var total; Lit w] /\
             (at (k + 2)).inst_outputs = [fits] /\
             (at j).inst_operands = [Var fits] /\
             (at j).inst_outputs = [])) slices
End

Triviality inl_has_decode_assert_head:
  inl_has_decode_assert (h::code) ==> inl_decode_suffix_opcode h
Proof
  simp[inl_has_decode_assert_def, inl_decode_suffix_opcode_def] >> metis_tac[]
QED

Triviality inl_has_decode_assert_index:
  !code. inl_has_decode_assert code ==>
    ?j. j < LENGTH code /\ (EL j code).inst_opcode = ASSERT /\
      !k. k < j ==> inl_decode_suffix_opcode (EL k code)
Proof
  Induct >> simp[inl_has_decode_assert_def] >> gen_tac >>
  disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- (qexists_tac `0` >> simp[]) >>
  first_x_assum (drule_then strip_assume_tac) >>
  qexists_tac `SUC j` >> simp[] >> Cases >> simp[]
QED

Triviality inl_window_suffix_safe:
  !code insts k lo hi roots discarded.
    code = DROP k insts /\ lo <= k /\ k <= hi /\ hi <= LENGTH insts /\
    (hi < LENGTH insts ==> ~inl_decode_suffix_opcode (EL hi insts)) /\
    (!j. lo <= j /\ j < hi /\ (EL j insts).inst_opcode = ASSERT ==>
       ?b. lo <= b /\ b < j /\ ~inl_decode_suffix_opcode (EL b insts) /\
           !p v. b < p /\ p <= j /\ v IN roots ==>
             ~MEM (Var v) (EL p insts).inst_operands) /\
    discarded SUBSET roots ==>
    inl_decode_suffix_no_stale_reads discarded code
Proof
  Induct >> simp[inl_decode_suffix_no_stale_reads_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> strip_tac >>
  `k < LENGTH insts` by
    (spose_not_then assume_tac >> fs[DROP_LENGTH_TOO_LONG]) >>
  `h = EL k insts /\ code = DROP (SUC k) insts` by
    metis_tac[DROP_CONS_EL, CONS_11] >>
  `inl_decode_suffix_opcode h` by metis_tac[inl_has_decode_assert_head] >>
  `k < hi` by
    (spose_not_then assume_tac >>
     `k = hi /\ hi < LENGTH insts` by decide_tac >> metis_tac[]) >>
  conj_tac
  >- (drule inl_has_decode_assert_index >> strip_tac >>
      `j + k < LENGTH insts` by (fs[LENGTH_DROP] >> decide_tac) >>
      `(EL (j+k) insts).inst_opcode = ASSERT` by metis_tac[EL_DROP] >>
      `!p. k <= p /\ p <= j+k ==> inl_decode_suffix_opcode (EL p insts)` by
        (rpt strip_tac >>
         Cases_on `p = j+k` >- simp[inl_decode_suffix_opcode_def] >>
         `p-k < j /\ p-k+k = p /\ p < LENGTH insts` by decide_tac >>
         qpat_assum `!i. i < j ==> _` (qspec_then `p-k` mp_tac) >>
         fs[EL_DROP]) >>
      `j+k < hi` by
        (spose_not_then assume_tac >>
         `k <= hi /\ hi <= j+k /\ hi < LENGTH insts` by decide_tac >>
         metis_tac[]) >>
      qpat_assum `!j. lo <= j /\ _ ==> _` (qspec_then `j+k` mp_tac) >>
      impl_tac >- (simp[] >> decide_tac) >>
      strip_tac >>
      `b < k` by
        (spose_not_then assume_tac >> `k <= b /\ b <= j+k` by decide_tac >>
         metis_tac[]) >>
      rpt strip_tac >>
      `v IN roots` by fs[SUBSET_DEF] >>
      `~MEM (Var v) (EL k insts).inst_operands` by
        (qpat_assum `!p v. b < p /\ _ ==> _`
           (qspecl_then [`k`, `v`] mp_tac) >> simp[]) >>
      qpat_assum `h = EL k insts` (fn th =>
        qpat_assum `MEM (Var v) h.inst_operands`
          (mp_tac o SUBS [th])) >> simp[]) >>
  qpat_assum `!insts k lo hi roots discarded. _ ==> _`
    (qspecl_then [`insts`, `SUC k`, `lo`, `hi`, `roots`,
      `discarded DIFF set h.inst_outputs`] mp_tac) >>
  simp[] >> impl_tac >- (fs[SUBSET_DEF] >> rpt conj_tac >> decide_tac) >>
  simp[]
QED

Triviality inl_window_cut_walk:
  lo <= k /\ k < hi /\ hi <= LENGTH insts /\
  (hi < LENGTH insts ==> ~inl_decode_suffix_opcode (EL hi insts)) /\
  (!j. lo <= j /\ j < hi /\ (EL j insts).inst_opcode = ASSERT ==>
     ?b. lo <= b /\ b < j /\ ~inl_decode_suffix_opcode (EL b insts) /\
         !p v. b < p /\ p <= j /\ v IN roots ==>
           ~MEM (Var v) (EL p insts).inst_operands) /\
  discarded SUBSET roots ==>
  inl_decode_no_stale_reads discarded (DROP k insts)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `k < LENGTH insts` by decide_tac >>
  `DROP k insts = EL k insts :: DROP (SUC k) insts` by metis_tac[DROP_CONS_EL] >>
  asm_rewrite_tac[Once inl_decode_no_stale_reads_def] >>
  IF_CASES_TAC
  >- (mp_tac (Q.INST [`code` |-> `DROP (SUC k) insts`, `k` |-> `SUC k`,
         `discarded` |-> `discarded DIFF set (EL k insts).inst_outputs`]
         (SPEC_ALL inl_window_suffix_safe)) >>
      impl_tac >- (fs[SUBSET_DEF] >> rpt conj_tac >> decide_tac) >> simp[]) >>
  `inl_decode_suffix_no_stale_reads discarded (DROP k insts)` suffices_by
    (pop_assum kall_tac >> metis_tac[]) >>
  irule inl_window_suffix_safe >>
  qexistsl_tac [`hi`, `insts`, `k`, `lo`, `roots`] >> simp[] >> decide_tac
QED

Triviality inl_restore_unwritten_decode_suffix:
  !code fn lbl bb k discarded.
    lookup_block lbl fn.fn_blocks = SOME bb /\ code = DROP k bb.bb_instructions /\
    (!v. v IN discarded ==> ?closing r roots.
      v IN roots /\ inl_restore_redefined_before_use fn closing r roots /\
      RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) (lbl,k)) ==>
    inl_decode_suffix_no_stale_reads discarded code
Proof
  Induct >> simp[inl_decode_suffix_no_stale_reads_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> disch_then assume_tac >>
  `k < LENGTH bb.bb_instructions` by
    (spose_not_then assume_tac >> fs[DROP_LENGTH_TOO_LONG]) >>
  `h = EL k bb.bb_instructions /\ code = DROP (SUC k) bb.bb_instructions` by
    metis_tac[DROP_CONS_EL, listTheory.CONS_11] >>
  `get_instruction bb k = SOME h` by simp[get_instruction_def] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!v. v IN discarded ==> _` (qspec_then `v` mp_tac) >>
      simp[] >> strip_tac >>
      fs[inl_restore_redefined_before_use_def] >> metis_tac[]) >>
  `inl_decode_suffix_opcode h` by metis_tac[inl_has_decode_assert_head] >>
  `~is_terminator h.inst_opcode` by
    (Cases_on `h.inst_opcode` >>
     fs[inl_decode_suffix_opcode_def, pure_decode_opcode_def,
        operand_only_opcode_def, is_terminator_def]) >>
  qpat_assum `!fn lbl bb k discarded. _ ==> inl_decode_suffix_no_stale_reads discarded code`
    (qspecl_then [`fn`, `lbl`, `bb`, `SUC k`, `discarded DIFF set h.inst_outputs`] mp_tac) >>
  simp[] >> impl_tac >-
    (rpt strip_tac >>
     `inl_restore_unwritten_edge fn v (lbl,k) (lbl,SUC k)` by
       (PURE_REWRITE_TAC [inl_restore_unwritten_edge_def] >>
        qexistsl_tac [`bb`, `h`] >> fs[] >> metis_tac[]) >>
     metis_tac[RTC_RULES_RIGHT1]) >>
  simp[]
QED

Theorem inl_restore_unwritten_decode_prefix:
  !code fn lbl bb k discarded.
    lookup_block lbl fn.fn_blocks = SOME bb /\ code = DROP k bb.bb_instructions /\
    (!v. v IN discarded ==> ?closing r roots.
      v IN roots /\ inl_restore_redefined_before_use fn closing r roots /\
      RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) (lbl,k)) ==>
    inl_decode_no_stale_reads discarded code
Proof
  Cases >> simp[inl_decode_no_stale_reads_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  IF_CASES_TAC
  >- (`k < LENGTH bb.bb_instructions` by
        (spose_not_then assume_tac >> fs[DROP_LENGTH_TOO_LONG]) >>
      `h = EL k bb.bb_instructions /\ t = DROP (SUC k) bb.bb_instructions` by
        metis_tac[DROP_CONS_EL, listTheory.CONS_11] >>
      `get_instruction bb k = SOME h` by simp[get_instruction_def] >>
      `~is_terminator h.inst_opcode` by fs[is_terminator_def] >>
      irule inl_restore_unwritten_decode_suffix >>
      qexistsl_tac [`bb`, `fn`, `SUC k`, `lbl`] >> simp[] >>
      rpt strip_tac >>
      `inl_restore_unwritten_edge fn v (lbl,k) (lbl,SUC k)` by
        (PURE_REWRITE_TAC [inl_restore_unwritten_edge_def] >>
         qexistsl_tac [`bb`, `h`] >> fs[] >> metis_tac[]) >>
      metis_tac[RTC_RULES_RIGHT1]) >>
  metis_tac[inl_restore_unwritten_decode_suffix]
QED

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

Theorem inl_restore_clone_targets:
  extend_window_targets (clone_instruction p ls inst) =
  MAP (\l. if MEM l ls then STRCAT p l else l) (extend_window_targets inst)
Proof
  `(clone_instruction p ls inst with inst_operands :=
     DROP 1 (clone_instruction p ls inst).inst_operands) =
   clone_instruction p ls (inst with inst_operands := DROP 1 inst.inst_operands)`
    by simp[clone_instruction_def, MAP_DROP] >>
  `(clone_instruction p ls inst).inst_opcode = inst.inst_opcode`
    by simp[clone_instruction_def] >>
  Cases_on `inst.inst_opcode` >>
  simp[extend_window_targets_def, clone_instruction_successors]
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
  EVERY (\l. test (l IN IMAGE (STRCAT p) targets))
        (extend_window_targets (clone_instruction p ls i)) =
  EVERY (\l. test (l IN targets)) (extend_window_targets i)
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
    (rpt strip_tac >> simp_tac bool_ss [Abbr `ci`] >>
     irule (BETA_RULE (Q.INST [`test` |-> `\b:bool. b`] inl_restore_clone_target_set)) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `!bb i. MEM bb bbs /\ MEM i bb.bb_instructions ==>
       EVERY (\l. l NOTIN IMAGE (STRCAT p) targets) (extend_window_targets (ci i)) =
       EVERY (\l. l NOTIN targets) (extend_window_targets i)` by
    (rpt strip_tac >> simp_tac bool_ss [Abbr `ci`] >>
     irule (BETA_RULE (Q.INST [`test` |-> `$~`] inl_restore_clone_target_set)) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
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

Theorem inl_restore_clone_get_instruction[local]:
  get_instruction (clone_basic_block p ls bb) k =
  OPTION_MAP (clone_instruction p ls) (get_instruction bb k)
Proof
  simp[get_instruction_def, EL_MAP, inl_restore_clone_block_fields] >> rw[]
QED

Theorem inl_restore_clone_unwritten_step[local]:
  EVERY (\bb. EVERY (\i. EVERY (\l. MEM l (fn_labels fn))
    (extend_window_targets i)) bb.bb_instructions) fn.fn_blocks /\
  inl_restore_unwritten_edge (clone_function p fn) (STRCAT p v)
    (STRCAT p l,k) next ==>
  ?l' k'. next = (STRCAT p l',k') /\
    inl_restore_unwritten_edge fn v (l,k) (l',k')
Proof
  simp[clone_function_def, LET_THM, inl_restore_unwritten_edge_def,
       inline_clone_lookup, AllCaseEqs(), inl_restore_clone_get_instruction] >>
  rpt strip_tac >> gvs[] >>
  gvs[inl_restore_clone_get_instruction, AllCaseEqs()] >>
  rename1 `lookup_block l fn.fn_blocks = SOME bb` >>
  rename1 `get_instruction bb k = SOME i` >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (fs[get_instruction_def, AllCaseEqs()] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM, EL_MEM]) >>
  `extend_window_targets (clone_instruction p (fn_labels fn) i) =
   MAP (STRCAT p) (extend_window_targets i)` by
    (irule (GEN_ALL (SPEC_ALL inl_restore_clone_targets_closed)) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  gvs[clone_instruction_def, MEM_MAP, stringTheory.STRCAT_11, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem inl_restore_clone_unwritten_path[local]:
  EVERY (\bb. EVERY (\i. EVERY (\l. MEM l (fn_labels fn))
    (extend_window_targets i)) bb.bb_instructions) fn.fn_blocks ==>
  !pos next. RTC (inl_restore_unwritten_edge (clone_function p fn) (STRCAT p v))
    pos next ==>
  !l k. pos = (STRCAT p l,k) ==>
    ?l' k'. next = (STRCAT p l',k') /\
      RTC (inl_restore_unwritten_edge fn v) (l,k) (l',k')
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT_RIGHT1 >> simp[] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`l`,`k`] mp_tac) >> simp[] >> strip_tac >>
  gvs[] >> drule_all inl_restore_clone_unwritten_step >>
  strip_tac >> metis_tac[RTC_RULES_RIGHT1]
QED

Theorem inl_restore_clone_redefined:
  EVERY (\bb. EVERY (\i. EVERY (\l. MEM l (fn_labels fn))
    (extend_window_targets i)) bb.bb_instructions) fn.fn_blocks /\
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v}) ==>
  inl_restore_redefined_before_use (clone_function p fn)
    (clone_basic_block p (fn_labels fn) closing) r
    (pointer_derived_vars (clone_function p fn) {STRCAT p v})
Proof
  simp[inl_restore_redefined_before_use_def, inl_restore_clone_block_fields] >>
  rpt strip_tac >>
  rename1 `w IN pointer_derived_vars (clone_function p fn) _` >>
  `w IN IMAGE (STRCAT p) (pointer_derived_vars fn {v})` by
    metis_tac[inl_restore_clone_derived_subset, SUBSET_DEF] >>
  gvs[IN_IMAGE] >>
  `?l'. lbl = STRCAT p l' /\
    RTC (inl_restore_unwritten_edge fn x) (closing.bb_label,SUC r) (l',k)` by
    (drule inl_restore_clone_unwritten_path >>
     disch_then (qspecl_then [`x`,`p`,`(STRCAT p closing.bb_label,SUC r)`,
        `(lbl,k)`,`closing.bb_label`,`SUC r`] mp_tac) >> simp[]) >>
  gvs[] >>
  fs[clone_function_def, inline_clone_lookup, inl_restore_clone_get_instruction,
    AllCaseEqs()] >>
  gvs[inl_restore_clone_get_instruction, AllCaseEqs(), clone_instruction_def,
      inline_da_clone_operand_var, stringTheory.STRCAT_11] >>
  metis_tac[]
QED

Theorem inl_restore_discipline_clone:
  inl_restore_discipline fn /\ ALL_DISTINCT (fn_labels fn) /\
  EVERY (\bb. EVERY (\i. EVERY (\l. MEM l (fn_labels fn))
    (extend_window_targets i)) bb.bb_instructions) fn.fn_blocks ==>
  inl_restore_discipline (clone_function p fn)
Proof
  simp[inl_restore_discipline_def, clone_function_def, LET_THM,
       MEM_MAP, inl_restore_clone_block_fields, EL_MAP, clone_instruction_def] >>
  rpt strip_tac >> gvs[] >>
  fs[inl_restore_clone_block_fields] >>
  `EL r (MAP (clone_instruction p (fn_labels fn)) y.bb_instructions) =
   clone_instruction p (fn_labels fn) (EL r y.bb_instructions)` by
    metis_tac[EL_MAP] >>
  fs[clone_instruction_def] >>
  qpat_x_assum `!closing r. _ ==> ?opening a mids v. _`
    (drule_all_then strip_assume_tac) >>
  `a < LENGTH opening.bb_instructions` by fs[extend_restore_ok_def] >>
  qexistsl_tac [`clone_basic_block p (fn_labels fn) opening`,`a`,
               `MAP (clone_basic_block p (fn_labels fn)) mids`,`STRCAT p v`] >>
  simp[inl_restore_clone_block_fields, EL_MAP, clone_instruction_def] >>
  conj_tac >- metis_tac[inl_restore_clone_window, fn_labels_def] >>
  conj_tac >- metis_tac[inl_restore_clone_confined, clone_function_def, LET_THM] >>
  metis_tac[inl_restore_clone_redefined, clone_function_def, LET_THM]
QED

Theorem inl_restore_nonterm_targets:
  ~is_terminator i.inst_opcode ==> extend_window_targets i = []
Proof
  Cases_on `i.inst_opcode` >> simp[extend_window_targets_def, is_terminator_def]
QED

Theorem inl_restore_prefix_nonterm:
  bb_well_formed bb /\ k < LENGTH bb.bb_instructions ==>
  EVERY (\i. ~is_terminator i.inst_opcode) (TAKE k bb.bb_instructions)
Proof
  simp[bb_well_formed_def, EVERY_EL, LENGTH_TAKE_EQ, EL_TAKE, MIN_DEF] >>
  rpt strip_tac >>
  `n < LENGTH bb.bb_instructions` by decide_tac >>
  res_tac >> decide_tac
QED

Theorem inl_restore_nontail_no_targets:
  bb_well_formed bb /\ MEM i bb.bb_instructions /\
  i <> LAST bb.bb_instructions ==> extend_window_targets i = []
Proof
  strip_tac >> irule inl_restore_nonterm_targets >>
  qpat_x_assum `MEM i _` (mp_tac o REWRITE_RULE [MEM_EL]) >>
  rpt strip_tac >>
  fs[bb_well_formed_def] >> metis_tac[LAST_EL]
QED

Theorem inl_restore_targets_through_bb_succs:
  bb_well_formed bb /\
  extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions) ==>
  (EVERY (\i. EVERY P (extend_window_targets i)) bb.bb_instructions =
   EVERY P (bb_succs bb))
Proof
  strip_tac >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `MEM (LAST bb.bb_instructions) bb.bb_instructions` by simp[LAST_MEM] >>
  Cases_on `bb.bb_instructions` >>
  fs[bb_succs_def, EVERY_MEM, MEM_nub] >>
  rw[EQ_IMP_THM] >>
  Cases_on `i = LAST (h::t)` >>
  metis_tac[inl_restore_nontail_no_targets, MEM]
QED

Theorem inl_restore_targets_label_positions:
  inst_wf i /\ scfg_label_positions i ==>
  extend_window_targets i = get_successors i
Proof
  Cases_on `i.inst_opcode` >>
  asm_simp_tac bool_ss [extend_window_targets_def, get_successors_def, is_terminator_def,
    instruction_accessors] >>
  simp[] >>
  simp[inst_wf_def, scfg_label_positions_def, label_positions_ok_def, scfg_nonlabel_successors] >>
  rw[] >>
  gvs[is_terminator_def, get_label_def, scfg_nonlabel_get_label, scfg_nonlabel_successors] >>
  metis_tac[EVERY_DROP]
QED

Theorem inl_restore_prefix_no_targets:
  bb_well_formed bb /\ k < LENGTH bb.bb_instructions ==>
  EVERY (\i. extend_window_targets i = []) (TAKE k bb.bb_instructions)
Proof
  strip_tac >> drule_all inl_restore_prefix_nonterm >>
  simp[EVERY_MEM] >> metis_tac[inl_restore_nonterm_targets]
QED

Theorem inl_restore_targets_tail:
  bb_well_formed bb /\ a < LENGTH bb.bb_instructions /\
  ~is_terminator (EL a bb.bb_instructions).inst_opcode /\
  extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions) ==>
  (EVERY (\i. EVERY P (extend_window_targets i)) (DROP (SUC a) bb.bb_instructions) =
   EVERY P (bb_succs bb))
Proof
  strip_tac >>
  `SUC a < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >> `a = PRE (LENGTH bb.bb_instructions)` by decide_tac >>
     fs[bb_well_formed_def] >> metis_tac[LAST_EL]) >>
  `EVERY (\i. EVERY P (extend_window_targets i)) (TAKE (SUC a) bb.bb_instructions)` by
    (drule_all inl_restore_prefix_no_targets >> simp[EVERY_MEM] >> metis_tac[EVERY_DEF]) >>
  drule_all inl_restore_targets_through_bb_succs >>
  disch_then (qspec_then `P` (SUBST1_TAC o SYM)) >>
  CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV (GSYM (Q.SPEC `SUC a` TAKE_DROP))))) >>
  simp[EVERY_APPEND]
QED

Theorem inl_restore_no_branch_before_restore[local]:
  bb_well_formed closing /\ r < LENGTH closing.bb_instructions ==>
  EVERY (\i. ~MEM i.inst_opcode [JMP;JNZ;DJMP])
    (if opening = closing
     then TAKE (r - SUC a) (DROP (SUC a) opening.bb_instructions)
     else TAKE r closing.bb_instructions)
Proof
  strip_tac >>
  imp_res_tac inl_restore_prefix_nonterm >>
  Cases_on `opening = closing` >> gvs[]
  >- (Cases_on `SUC a <= r`
      >- (`r - SUC a + SUC a = r` by decide_tac >>
          simp[TAKE_DROP_SWAP, EVERY_MEM] >>
          fs[EVERY_MEM] >> metis_tac[is_terminator_def, MEM_DROP_IMP]) >>
      `r - SUC a = 0` by decide_tac >> simp[]) >>
  fs[EVERY_MEM] >> metis_tac[is_terminator_def]
QED

Theorem inl_restore_window_cfg:
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) bbs /\
  MEM opening bbs /\ MEM closing bbs /\ EVERY (\bb. MEM bb bbs) mids /\
  a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions ==>
  (extend_restore_ok bbs opening a mids closing r <=>
   (?v. (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
        (EL a opening.bb_instructions).inst_outputs = [v] /\
        (EL r closing.bb_instructions).inst_opcode = SETFMP /\
        (EL r closing.bb_instructions).inst_operands = [Var v] /\
        EVERY (\i. ~MEM v i.inst_outputs /\
          ~MEM i.inst_opcode
            [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
             INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI])
          (inl_restore_interior opening a mids closing r) /\
        if opening = closing then mids = [] /\ a < r
        else inl_restore_cfg_region bbs opening mids closing))
Proof
  strip_tac >>
  `!bb. MEM bb bbs ==> bb_well_formed bb /\
     extend_window_targets (LAST bb.bb_instructions) =
     get_successors (LAST bb.bb_instructions)` by fs[EVERY_MEM] >>
  `!P bb. MEM bb bbs ==>
      (EVERY (\i. EVERY P (extend_window_targets i)) bb.bb_instructions =
       EVERY P (bb_succs bb))` by
    metis_tac[inl_restore_targets_through_bb_succs] >>
  `EVERY (\i. ~MEM i.inst_opcode [JMP;JNZ;DJMP])
    (if opening = closing
     then TAKE (r - SUC a) (DROP (SUC a) opening.bb_instructions)
     else TAKE r closing.bb_instructions)` by
    (irule inl_restore_no_branch_before_restore >> fs[EVERY_MEM]) >>
  `!P. EVERY (\i. EVERY P (extend_window_targets i)) (TAKE a opening.bb_instructions)` by
    (gen_tac >>
     `EVERY (\i. extend_window_targets i = []) (TAKE a opening.bb_instructions)` by
       metis_tac[inl_restore_prefix_no_targets] >>
     fs[EVERY_MEM] >> metis_tac[EVERY_DEF]) >>
  `(EL a opening.bb_instructions).inst_opcode = DALLOCA ==>
    !P. EVERY (\i. EVERY P (extend_window_targets i)) (DROP (SUC a) opening.bb_instructions) =
        EVERY P (bb_succs opening)` by
    (rpt strip_tac >> irule inl_restore_targets_tail >> metis_tac[is_terminator_def]) >>
  `!P. EVERY (\bb. EVERY (\i. EVERY P (extend_window_targets i)) bb.bb_instructions) mids =
       EVERY (\bb. EVERY P (bb_succs bb)) mids` by
    (gen_tac >> irule EVERY_CONG >> fs[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `(EL a opening.bb_instructions).inst_opcode = DALLOCA` >>
  fs[] >> simp[extend_restore_ok_def, inl_restore_interior_def, inl_restore_cfg_region_def, LET_THM,
               GSYM CONJ_ASSOC, LEFT_EXISTS_AND_THM] >>
  metis_tac[]
QED

Theorem inl_restore_callee_region_edges:
  inline_cfg_namespace caller callee cut ret p callee_entry /\
  inline_cfg_edges caller callee out cut ret p callee_entry exit_pred /\
  opening_label IN set (fn_labels callee) /\ middle_set SUBSET set (fn_labels callee) /\
  targets SUBSET set (fn_labels callee) /\ callee_entry NOTIN targets /\
  (!l. l = opening_label \/ l IN middle_set ==> ~exit_pred l) /\
  (!a d. fn_cfg_edge callee a d ==> (d IN targets <=> a = opening_label \/ a IN middle_set)) ==>
  !a d. fn_cfg_edge out a d ==>
    (d IN IMAGE (STRCAT p) targets <=> a = STRCAT p opening_label \/ a IN IMAGE (STRCAT p) middle_set)
Proof
  rw[inline_cfg_edges_def, inline_cfg_namespace_def, IN_IMAGE, SUBSET_DEF, AllCaseEqs()] >>
  metis_tac[inline_cfg_edge_labels, stringTheory.STRCAT_11]
QED

Theorem inl_restore_caller_region_edges:
  inline_cfg_namespace caller callee cut ret p entry /\
  inline_cfg_edges caller callee out cut ret p entry exits /\
  opening_label IN set (fn_labels caller) /\ middle_set SUBSET set (fn_labels caller) /\
  targets SUBSET set (fn_labels caller) /\ cut NOTIN middle_set /\
  (!a d. fn_cfg_edge caller a d ==> (d IN targets <=> a = opening_label \/ a IN middle_set)) ==>
  !a d. fn_cfg_edge out a d ==>
    (d IN targets <=> a = (if opening_label = cut then ret else opening_label) \/ a IN middle_set)
Proof
  rw[inline_cfg_edges_def, inline_cfg_namespace_def, SUBSET_DEF, AllCaseEqs()] >>
  metis_tac[inline_cfg_edge_labels]
QED

Theorem inl_restore_cfg_region_by_label:
  ALL_DISTINCT (fn_labels fn) /\
  MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids ==>
  (inl_restore_cfg_region fn.fn_blocks opening mids closing <=>
   opening.bb_label NOTIN (closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)) /\
   (HD fn.fn_blocks).bb_label NOTIN (closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)) /\
   !a d. fn_cfg_edge fn a d ==>
     (d IN (closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)) <=>
        a = opening.bb_label \/ a IN set (MAP (\b. b.bb_label) mids)))
Proof
  strip_tac >>
  `MEM (HD fn.fn_blocks) fn.fn_blocks` by
    (Cases_on `fn.fn_blocks` >> fs[]) >>
  `!b b'. MEM b fn.fn_blocks /\ MEM b' fn.fn_blocks ==>
     (b.bb_label = b'.bb_label <=> b = b')` by
    metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
  `!b. MEM b fn.fn_blocks ==>
    (MEM b.bb_label (MAP (\bb. bb.bb_label) mids) <=> MEM b mids)` by
    (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!b d. MEM b fn.fn_blocks ==>
      (fn_cfg_edge fn b.bb_label d <=> MEM d (bb_succs b))` by
    metis_tac[cfgNormSupplySimTheory.fn_cfg_edge_member_label] >>
  simp[inl_restore_cfg_region_def, LET_THM, EVERY_MEM] >>
  simp_tac bool_ss[fn_cfg_edge_def, GSYM PULL_EXISTS] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem inl_restore_clone_segment:
  inline_da_clone_layout p labs args outs ret bb tb /\
  bb.bb_instructions = pre ++ seg ++ post /\
  EVERY (\i. ~is_param_opcode i.inst_opcode /\
             i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) seg ==>
  TAKE (LENGTH seg)
    (DROP (LENGTH (FST (rewrite_inline_insts args outs ret
         (MAP (clone_instruction p labs) pre) 0)))
       (MAP inline_inst_fields tb.bb_instructions)) =
  MAP inline_inst_fields (MAP (clone_instruction p labs) seg)
Proof
  strip_tac >>
  `!k. rewrite_inline_insts args outs ret (MAP (clone_instruction p labs) seg) k =
        (MAP (clone_instruction p labs) seg,k)` by
    (gen_tac >> irule inl_restore_interior_rewrite >>
     fs[EVERY_MAP, clone_instruction_def]) >>
  fs[inline_da_clone_layout_def, rewrite_inline_insts_append,
     MAP_APPEND, DROP_APPEND, TAKE_APPEND1] >>
  simp_tac bool_ss [GSYM MAP_DROP] >> simp[DROP_EQ_NIL, TAKE_APPEND1]
QED

Theorem inl_restore_rewrite_edge_origin[local]:
  MEM j (FST (rewrite_inline_inst args outs ret (clone_instruction p labs i) k)) /\
  is_pointer_preserving_op j.inst_opcode /\
  MEM (Var u) j.inst_operands /\ MEM v j.inst_outputs ==>
  MEM (Var u) args \/
  (?x. u = STRCAT p x /\ MEM (Var x) i.inst_operands /\
     ((i.inst_opcode = RET \/ i.inst_opcode = RETFMP) \/
      is_pointer_preserving_op i.inst_opcode /\
      ?y. v = STRCAT p y /\ MEM y i.inst_outputs))
Proof
  Cases_on `is_param_opcode i.inst_opcode` >-
    (Cases_on `k < LENGTH args` >>
     simp[rewrite_inline_inst_def, clone_instruction_def] >> strip_tac >> gvs[]
     >- metis_tac[EL_MEM] >>
     Cases_on `i.inst_opcode` >> fs[is_param_opcode_def, is_pointer_preserving_op_def]) >>
  Cases_on `i.inst_opcode = RET \/ i.inst_opcode = RETFMP`
  >- (simp[rewrite_inline_inst_def, clone_instruction_def, MEM_APPEND, indexedListsTheory.MEM_MAPi] >>
      strip_tac >> gvs[] >>
      disj2_tac >>
      `MEM (Var u) (MAP (clone_operand p labs) i.inst_operands)` by
        (dxrule_then assume_tac EL_MEM >> fs[MEM_FILTER] >>
         metis_tac[rich_listTheory.MEM_TAKE]) >>
      gvs[inline_da_clone_operand_var]) >>
  simp[rewrite_inline_inst_def, clone_instruction_def, inline_da_clone_operand_var,
       MEM_MAP] >> strip_tac >> gvs[inline_da_clone_operand_var, MEM_MAP] >>
  metis_tac[]
QED

Theorem inl_restore_raw_splice_edge_origin[local]:
  inline_call_site p ret n caller callee b k = (next,raw) ==>
  !u v. inline_ptr_edge raw u v ==>
    inline_ptr_edge caller u v \/
    (?x y. u = STRCAT p x /\ v = STRCAT p y /\ inline_ptr_edge callee x y) \/
    MEM (Var u) (rotate_invoke_ops (EL k (EL b caller.fn_blocks).bb_instructions).inst_operands) \/
    (?x j. u = STRCAT p x /\ MEM j (fn_insts callee) /\
           (j.inst_opcode = RET \/ j.inst_opcode = RETFMP) /\ MEM (Var x) j.inst_operands)
Proof
  rpt strip_tac >>
  qpat_x_assum `inline_ptr_edge raw _ _` (strip_assume_tac o REWRITE_RULE [inline_ptr_edge_def]) >>
  `MEM i (fn_insts (SND (inline_call_site p ret n caller callee b k)))` by simp[] >>
  drule inline_call_site_fields_origin >> strip_tac
  >- metis_tac[inline_ptr_edge_def]
  >- fs[is_pointer_preserving_op_def] >>
  gvs[oEL_THM] >>
  `?cb ci idx. MEM cb (clone_function p callee).fn_blocks /\
      MEM ci cb.bb_instructions /\ MEM ri (FST (rewrite_inline_inst
        (rotate_invoke_ops (EL k (EL b caller.fn_blocks).bb_instructions).inst_operands)
        (EL k (EL b caller.fn_blocks).bb_instructions).inst_outputs ret ci idx))` by
    (fs[MEM_fn_insts_blocks_iff] >> metis_tac[rewrite_inline_blocks_mem]) >>
  `MEM ci (fn_insts (clone_function p callee))` by
    metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM] >>
  drule clone_function_inst_origin >> strip_tac >>
  fs[inline_inst_fields_def] >>
  `is_pointer_preserving_op ri.inst_opcode /\ MEM (Var u) ri.inst_operands /\
    MEM v ri.inst_outputs` by simp[] >>
  drule_all inl_restore_rewrite_edge_origin >> strip_tac >>
  metis_tac[inline_ptr_edge_def]
QED

Theorem inl_restore_splice_edge_origin:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,k) ==>
  !u v. inline_ptr_edge out u v ==>
    inline_ptr_edge caller u v \/
    (?x y. u = STRCAT (inline_prefix ist.is_inline_count) x /\
           v = STRCAT (inline_prefix ist.is_inline_count) y /\
           inline_ptr_edge callee x y) \/
    MEM (Var u) (rotate_invoke_ops (EL k (EL b caller.fn_blocks).bb_instructions).inst_operands) \/
    (?x j. u = STRCAT (inline_prefix ist.is_inline_count) x /\ MEM j (fn_insts callee) /\
           (j.inst_opcode = RET \/ j.inst_opcode = RETFMP) /\ MEM (Var x) j.inst_operands)
Proof
  strip_tac >> drule inline_one_site_cases >> strip_tac >>
  gvs[] >>
  drule inl_restore_raw_splice_edge_origin >>
  simp[inline_ptr_edge_fields, inline_ptr_fields_fix_phis]
QED

Theorem inl_restore_derived_in_fn_all_vars[local]:
  MEM a (cfgTransform$fn_all_vars fn) ==>
  pointer_derived_vars fn {a} SUBSET set (cfgTransform$fn_all_vars fn)
Proof
  strip_tac >> irule pointer_derived_vars_least >> simp[] >>
  fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  metis_tac[cfgTransformProofsTheory.inst_output_in_fn_all_vars]
QED

Theorem inl_restore_call_use_excluded:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  inl_restore_confined fn opening a mids closing r /\
  MEM i (fn_insts fn) /\ MEM i.inst_opcode [INVOKE;RET;RETFMP] /\
  MEM (Var u) i.inst_operands /\ (EL a opening.bb_instructions).inst_outputs = [v] ==>
  u NOTIN pointer_derived_vars fn {v}
Proof
  strip_tac >> irule inl_restore_excludes_external_uses >>
  qexistsl_tac [`a`, `closing`, `i`, `mids`, `opening`, `r`] >> simp[] >>
  fs[extend_restore_ok_def, LET_THM, inl_restore_interior_def, EVERY_MEM] >>
  (conj_tac >- (CCONTR_TAC >> gvs[]) >>
   strip_tac >>
   qpat_x_assum `!j. MEM j (if _ then _ else _) ==> ~MEM _ _ /\ _`
     (qspec_then `i` mp_tac) >> simp[])
QED

Theorem inl_restore_splice_caller_derived:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,k) /\
  inliner_site_fresh C ist /\ MEM caller (reachable_ctx C).ctx_functions /\
  extend_restore_ok caller.fn_blocks opening a mids closing r /\
  inl_restore_confined caller opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] ==>
  pointer_derived_vars out {v} SUBSET pointer_derived_vars caller {v}
Proof
  strip_tac >>
  drule inl_restore_splice_edge_origin >> disch_then drule >> strip_tac >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  qabbrev_tac `call = EL k (EL b caller.fn_blocks).bb_instructions` >>
  `MEM call (fn_insts caller)` by
    (simp[Abbr `call`, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `MEM v (cfgTransform$fn_all_vars caller)` by
    (fs[extend_restore_ok_def, LET_THM] >>
     metis_tac[cfgTransformProofsTheory.inst_output_in_fn_all_vars, EL_MEM, MEM]) >>
  `!u x. u IN pointer_derived_vars caller {v} ==>
      u <> STRCAT (inline_prefix ist.is_inline_count) x` by
    (drule inl_restore_derived_in_fn_all_vars >>
     simp[SUBSET_DEF] >>
     metis_tac[functionInlinerSiteFitFreshVarsTheory.inl_fit_reachable_var_fresh]) >>
  `!u. MEM (Var u) (rotate_invoke_ops call.inst_operands) ==>
      u NOTIN pointer_derived_vars caller {v}` by
    (rpt strip_tac >>
     `MEM (Var u) call.inst_operands` by
       (Cases_on `call.inst_operands` >> fs[rotate_invoke_ops_def, MEM_APPEND]) >>
     metis_tac[inl_restore_call_use_excluded, MEM]) >>
  irule pointer_derived_vars_least >>
  simp[roots_in_pointer_derived_vars, SUBSET_DEF] >>
  rpt strip_tac >>
  `inline_ptr_edge out u v'` by metis_tac[inline_ptr_edge_def] >>
  metis_tac[inline_ptr_edge_def, pointer_derived_vars_forward, FINITE_INSERT, FINITE_EMPTY]
QED

Theorem inl_restore_splice_callee_derived:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,k) /\
  inliner_site_fresh C ist /\ MEM caller (reachable_ctx C).ctx_functions /\
  extend_restore_ok callee.fn_blocks opening a mids closing r /\
  inl_restore_confined callee opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] ==>
  pointer_derived_vars out {STRCAT (inline_prefix ist.is_inline_count) v} SUBSET
  IMAGE (STRCAT (inline_prefix ist.is_inline_count)) (pointer_derived_vars callee {v})
Proof
  strip_tac >>
  drule inl_restore_splice_edge_origin >> disch_then drule >> strip_tac >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `call = EL k (EL b caller.fn_blocks).bb_instructions` >>
  `MEM call (fn_insts caller)` by
    (simp[Abbr `call`, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `!i w. MEM i (fn_insts caller) /\ MEM (Var w) i.inst_operands ==> !x. w <> STRCAT p x` by
    (rpt strip_tac >>
     `MEM w (cfgTransform$fn_all_vars caller)` by
       (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
        metis_tac[cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars]) >>
     simp[Abbr `p`] >> metis_tac[functionInlinerSiteFitFreshVarsTheory.inl_fit_reachable_var_fresh]) >>
  `!u. MEM (Var u) (rotate_invoke_ops call.inst_operands) ==> !x. u <> STRCAT p x` by
    (rpt strip_tac >>
     `MEM (Var u) call.inst_operands` by
       (qpat_assum `call.inst_operands = _`
          (fn th => fs[th, rotate_invoke_ops_def, MEM_APPEND])) >>
     metis_tac[]) >>
  `!u i. MEM i (fn_insts callee) /\ (i.inst_opcode = RET \/ i.inst_opcode = RETFMP) /\
     MEM (Var u) i.inst_operands ==> u NOTIN pointer_derived_vars callee {v}` by
     (rpt strip_tac >> metis_tac[inl_restore_call_use_excluded, MEM]) >>
  irule pointer_derived_vars_least >>
  simp[roots_in_pointer_derived_vars, SUBSET_DEF, IN_IMAGE, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `MEM w inst.inst_outputs` >>
  rename1 `MEM (Var (STRCAT p x)) inst.inst_operands` >>
  `inline_ptr_edge out (STRCAT p x) w` by metis_tac[inline_ptr_edge_def] >>
  qpat_x_assum `!a b. inline_ptr_edge out a b ==> _` drule >> strip_tac >>
  fs[stringTheory.STRCAT_11] >>
  metis_tac[inline_ptr_edge_def, pointer_derived_vars_forward, FINITE_INSERT, FINITE_EMPTY]
QED

Theorem inl_restore_splice_setfmp_origin:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  MEM inst (fn_insts out) /\ inst.inst_opcode = SETFMP ==>
  MEM inst (fn_insts caller) \/
  ?src. MEM src (fn_insts callee) /\ src.inst_opcode = SETFMP /\
    inline_inst_fields inst =
    inline_inst_fields (clone_instruction (inline_prefix ist.is_inline_count) (fn_labels callee) src)
Proof
  strip_tac >>
  `inst.inst_opcode <> PHI` by simp[] >>
  drule_all inline_one_site_nonphi_origin >> strip_tac >>
  drule inline_call_site_fields_origin >> strip_tac >> gvs[] >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `ret = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `args = rotate_invoke_ops (EL i bb.bb_instructions).inst_operands` >>
  qabbrev_tac `outs = (EL i bb.bb_instructions).inst_outputs` >>
  `ri.inst_opcode = SETFMP` by fs[inline_inst_fields_def] >>
  `ri.inst_opcode <> ASSIGN /\ ri.inst_opcode <> JMP` by simp[] >>
  `MEM ri (fn_insts (clone_function p callee))` by
    (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[rewrite_inline_blocks_survivor]) >>
  drule clone_function_inst_origin >> strip_tac >>
  fs[inline_inst_fields_def, clone_instruction_def] >>
  metis_tac[]
QED

Theorem inl_restore_after_dalloca[local]:
  param_layout_ok fn /\ MEM bb fn.fn_blocks /\ a < LENGTH bb.bb_instructions /\
  (EL a bb.bb_instructions).inst_opcode = DALLOCA ==>
  no_param_insts (DROP a bb.bb_instructions)
Proof
  Cases_on `fn.fn_blocks` >> simp[param_layout_ok_def] >>
  rename1 `fn.fn_blocks = entry::rest` >> strip_tac >>
  Cases_on `bb = entry` >> gvs[]
  >- (qabbrev_tac `P = \x. x.inst_opcode <> INVOKE /\ x.inst_opcode <> DALLOCA` >>
      qabbrev_tac `pre = TAKE a bb.bb_instructions` >>
      qabbrev_tac `post = DROP a bb.bb_instructions` >>
      `post = EL a bb.bb_instructions :: DROP (SUC a) bb.bb_instructions` by
        simp[Abbr`post`, DROP_CONS_EL] >>
      `dropWhile P post = post` by
        (qpat_assum `post = _::_` (fn th => pure_once_rewrite_tac[th]) >>
         simp[Abbr`P`]) >>
      `no_param_insts (dropWhile P (pre ++ post))` by
        simp[Abbr`pre`, Abbr`post`] >>
      `no_param_insts post` suffices_by simp[Abbr`post`] >>
      Cases_on `EVERY P pre` >- (fs[dropWhile_APPEND_EVERY] >> metis_tac[]) >>
      `EXISTS ($~ o P) pre` by
        (qpat_x_assum `~EVERY P pre` mp_tac >>
         simp_tac bool_ss [EVERY_NOT_EXISTS, combinTheory.o_DEF]) >>
      `dropWhile P (pre ++ post) = dropWhile P pre ++ post` by
        metis_tac[dropWhile_APPEND_EXISTS] >>
      qpat_x_assum `no_param_insts (dropWhile P (pre ++ post))` mp_tac >>
      qpat_assum `dropWhile P (pre ++ post) = _` (fn th => pure_once_rewrite_tac[th]) >>
      simp_tac bool_ss [callLayoutDefsTheory.no_param_insts_def, EVERY_APPEND]) >>
  fs[EVERY_MEM, callLayoutDefsTheory.no_param_insts_def] >> metis_tac[MEM_DROP_IMP]
QED

Theorem inl_restore_window_interior_ordinary:
  param_layout_ok fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r ==>
  EVERY (\i. ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP)
    (inl_restore_interior opening a mids closing r)
Proof
  strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
    EVERY (\bb. MEM bb fn.fn_blocks) mids /\ a < LENGTH opening.bb_instructions /\
    (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (opening <> closing ==> ~MEM (HD fn.fn_blocks) (closing::mids)) /\
    EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP)
      (inl_restore_interior opening a mids closing r)` by
    (fs[extend_restore_ok_def, inl_restore_interior_def, LET_THM, EVERY_MEM] >>
     Cases_on `opening = closing` >> gvs[] >> metis_tac[]) >>
  `no_param_insts (DROP (SUC a) opening.bb_instructions)` by
    (`no_param_insts (DROP a opening.bb_instructions)` by
       (irule inl_restore_after_dalloca >> simp[is_param_opcode_def] >> metis_tac[]) >>
     fs[callLayoutDefsTheory.no_param_insts_def, EVERY_MEM] >>
     `DROP (SUC a) opening.bb_instructions = DROP 1 (DROP a opening.bb_instructions)` by
       simp[rich_listTheory.DROP_DROP_T, ADD1] >>
     metis_tac[MEM_DROP_IMP]) >>
  `!bb. MEM bb fn.fn_blocks /\ bb <> HD fn.fn_blocks ==> no_param_insts bb.bb_instructions` by
    (Cases_on `fn.fn_blocks` >> gvs[param_layout_ok_def, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `opening = closing` >>
  fs[inl_restore_interior_def, callLayoutDefsTheory.no_param_insts_def,
     EVERY_MEM, MEM_APPEND, MEM_FLAT, MEM_MAP] >>
  metis_tac[MEM_TAKE]
QED

Theorem inl_restore_clone_segment_split:
  inline_da_clone_layout p labs args outs ret bb tb /\ bb.bb_instructions = pre ++ seg ++ post /\
  EVERY (\i. ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) seg ==>
  ?left middle right.
    tb.bb_instructions = left ++ middle ++ right /\
    LENGTH left = LENGTH (FST (rewrite_inline_insts args outs ret
      (MAP (clone_instruction p labs) pre) 0)) /\
    MAP inline_inst_fields middle = MAP inline_inst_fields (MAP (clone_instruction p labs) seg) /\
    (post = [] ==> right = [])
Proof
  strip_tac >>
  `!k. rewrite_inline_insts args outs ret (MAP (clone_instruction p labs) seg) k =
     (MAP (clone_instruction p labs) seg,k)` by
     (gen_tac >> irule inl_restore_interior_rewrite >>
      fs[EVERY_MAP, clone_instruction_def]) >>
  qpat_x_assum `inline_da_clone_layout _ _ _ _ _ _ _` mp_tac >>
  simp[inline_da_clone_layout_def, MAP_APPEND, rewrite_inline_insts_append] >>
  strip_tac >>
  qpat_x_assum `MAP _ tb.bb_instructions = _` mp_tac >>
  pure_rewrite_tac[APPEND_ASSOC, Once MAP_EQ_APPEND] >>
  strip_tac >>
  qpat_x_assum `_ ++ _ = MAP _ _` (mp_tac o SYM) >>
  simp[Once MAP_EQ_APPEND] >>
  strip_tac >>
  qexistsl_tac [`l10'`, `l20'`, `l20`] >> simp[APPEND_ASSOC] >>
  conj_tac >-
    (qpat_x_assum `MAP _ _ = MAP _ l10'`
      (mp_tac o AP_TERM (Term `LENGTH : (opcode # operand list # string list) list -> num`)) >>
     simp[]) >>
  strip_tac >> fs[rewrite_inline_insts_def]
QED

Theorem inl_restore_list_cut[local]:
  a < r /\ r < LENGTH xs ==>
  xs = TAKE a xs ++ [EL a xs] ++ TAKE (r - SUC a) (DROP (SUC a) xs) ++
    [EL r xs] ++ DROP (SUC r) xs
Proof
  strip_tac >>
  `a < LENGTH xs /\ r - SUC a < LENGTH (DROP (SUC a) xs) /\
    SUC a + (r - SUC a) = r /\ SUC (r - SUC a) + SUC a = SUC r` by
    (simp[] >> decide_tac) >>
  qspecl_then [`a`, `xs`] mp_tac rich_listTheory.TAKE_DROP_SUC >> simp[] >>
  qspecl_then [`r - SUC a`, `DROP (SUC a) xs`] mp_tac rich_listTheory.TAKE_DROP_SUC >>
  simp[rich_listTheory.DROP_DROP_T, EL_DROP, ADD_COMM, APPEND_ASSOC] >> metis_tac[APPEND_ASSOC]
QED

Theorem inl_restore_clone_same_block_window:
  extend_restore_ok fn.fn_blocks bb a [] bb r /\
  param_layout_ok fn /\
  inline_da_clone_layout p labs args outs ret bb tb /\ MEM tb tbs ==>
  ?ta tr.
    inline_inst_fields (EL ta tb.bb_instructions) =
      inline_inst_fields (clone_instruction p labs (EL a bb.bb_instructions)) /\
    inline_inst_fields (EL tr tb.bb_instructions) =
      inline_inst_fields (clone_instruction p labs (EL r bb.bb_instructions)) /\
    MAP inline_inst_fields (inl_restore_interior tb ta [] tb tr) =
      MAP inline_inst_fields (MAP (clone_instruction p labs) (inl_restore_interior bb a [] bb r)) /\
    extend_restore_ok tbs tb ta [] tb tr
Proof
  strip_tac >>
  drule_all inl_restore_window_interior_ordinary >>
  simp[inl_restore_interior_def] >> strip_tac >>
  `a < r /\ r < LENGTH bb.bb_instructions /\
    (EL a bb.bb_instructions).inst_opcode = DALLOCA /\
    (EL r bb.bb_instructions).inst_opcode = SETFMP` by
      fs[extend_restore_ok_def, LET_THM] >>
  qabbrev_tac `middle_code = TAKE (r - SUC a) (DROP (SUC a) bb.bb_instructions)` >>
  qabbrev_tac `window_code = [EL a bb.bb_instructions] ++ middle_code ++ [EL r bb.bb_instructions]` >>
  `bb.bb_instructions = TAKE a bb.bb_instructions ++ window_code ++ DROP (SUC r) bb.bb_instructions` by
    (simp[Abbr `window_code`, Abbr `middle_code`, APPEND_ASSOC] >> metis_tac[inl_restore_list_cut, APPEND_ASSOC]) >>
  `EVERY (\i. ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) window_code` by
     simp[Abbr `window_code`, EVERY_APPEND, is_param_opcode_def] >>
  drule_all inl_restore_clone_segment_split >> strip_tac >>
  qpat_x_assum `bb.bb_instructions = _` kall_tac >>
  Cases_on `middle` >> fs[Abbr `window_code`, MAP_APPEND, MAP_EQ_CONS] >>
  fs[MAP_EQ_APPEND] >>
  rename1 `MAP inline_inst_fields (MAP (clone_instruction p labs) middle_code) = MAP inline_inst_fields zs` >>
  rename1 `inline_inst_fields alloc_inst = inline_inst_fields (clone_instruction _ _ (EL a bb.bb_instructions))` >>
  rename1 `inline_inst_fields (clone_instruction _ _ (EL r bb.bb_instructions)) = inline_inst_fields restore_inst` >>
  `tb.bb_instructions = left ++ [alloc_inst] ++ zs ++ [restore_inst] ++ right` by
    simp[APPEND_ASSOC] >>
  qpat_x_assum `LENGTH left = _` kall_tac >>
  `EL (LENGTH left) tb.bb_instructions = alloc_inst /\
    EL (SUC (LENGTH left + LENGTH zs)) tb.bb_instructions = restore_inst /\
    TAKE (LENGTH zs) (DROP (SUC (LENGTH left)) tb.bb_instructions) = zs` by
    (qpat_x_assum `tb.bb_instructions = left ++ [alloc_inst] ++ zs ++ [restore_inst] ++ right` SUBST1_TAC >>
     simp[EL_APPEND_EQN, DROP_APPEND, TAKE_APPEND1, APPEND_ASSOC, ADD1, LESS_EQ_ADD, DROP_LENGTH_TOO_LONG]) >>
  qexistsl_tac [`LENGTH left`, `SUC (LENGTH left + LENGTH zs)`] >>
  `LENGTH left < LENGTH tb.bb_instructions /\
    SUC (LENGTH left + LENGTH zs) < LENGTH tb.bb_instructions` by simp[] >>
  `SUC (LENGTH left + LENGTH zs) - SUC (LENGTH left) = LENGTH zs` by decide_tac >>
  rpt (qpat_x_assum `tb.bb_instructions = _` kall_tac) >>
  conj_tac >- simp[EL_APPEND_EQN] >>
  conj_tac >- (simp[EL_APPEND_EQN, ADD1] >> metis_tac[]) >>
  conj_tac >- (simp[inl_restore_interior_def, DROP_APPEND, DROP_LENGTH_TOO_LONG, TAKE_APPEND1,
                   Abbr `middle_code`, ADD1, LESS_EQ_ADD] >> metis_tac[]) >>
  `!i. MEM i zs ==> ?j. MEM j middle_code /\
      inline_inst_fields i = inline_inst_fields (clone_instruction p labs j)` by
    (rpt strip_tac >>
     `MEM (inline_inst_fields i) (MAP inline_inst_fields zs)` by (simp[MEM_MAP] >> metis_tac[]) >>
     qpat_x_assum `_ = MAP inline_inst_fields zs` (fn th =>
       qpat_x_assum `MEM (inline_inst_fields i) (MAP inline_inst_fields zs)`
         (mp_tac o REWRITE_RULE [GSYM th])) >>
     simp[MEM_MAP, MAP_MAP_o, combinTheory.o_DEF] >>
     metis_tac[]) >>
  qpat_x_assum `t = _` kall_tac >>
  qpat_x_assum `l20 = _` kall_tac >>
  qpat_x_assum `extend_restore_ok _ _ _ _ _ _` mp_tac >>
  simp[extend_restore_ok_def, LET_THM] >> strip_tac >>
  `middle_code = TAKE (r - SUC a) (DROP (SUC a) bb.bb_instructions)` by
    metis_tac[markerTheory.Abbrev_def] >>
  simp[extend_restore_ok_def, LET_THM] >>
  conj_tac >-
    (qexists_tac `STRCAT p v` >>
     fs[inline_inst_fields_def, clone_instruction_def, clone_operand_def] >>
     simp[EVERY_MEM] >> gen_tac >> disch_tac >>
     qpat_x_assum `!i. MEM i zs ==> _` drule >> strip_tac >>
     qpat_x_assum `EVERY (\i. ~MEM v i.inst_outputs /\ _) _`
       (qspec_then `j` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[MEM_MAP, stringTheory.STRCAT_11]) >>
  simp[EVERY_MEM] >> gen_tac >> disch_tac >>
  qpat_x_assum `!i. MEM i zs ==> _` drule >> strip_tac >>
  qpat_x_assum `EVERY (\i. i.inst_opcode <> JMP /\ _) _`
    (qspec_then `j` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  fs[inline_inst_fields_def, clone_instruction_def]
QED

Theorem inl_restore_clone_multiblock_layout:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\ opening <> closing /\
  param_layout_ok fn /\ dest opening <> dest closing /\
  (!bb. MEM bb fn.fn_blocks ==> inline_da_clone_layout p labs args outs ret bb (dest bb)) ==>
  ?ta.
    ta < LENGTH (dest opening).bb_instructions /\
    r < LENGTH (dest closing).bb_instructions /\
    inline_inst_fields (EL ta (dest opening).bb_instructions) =
      inline_inst_fields (clone_instruction p labs (EL a opening.bb_instructions)) /\
    inline_inst_fields (EL r (dest closing).bb_instructions) =
      inline_inst_fields (clone_instruction p labs (EL r closing.bb_instructions)) /\
    MAP inline_inst_fields (inl_restore_interior (dest opening) ta (MAP dest mids) (dest closing) r) =
      MAP inline_inst_fields (MAP (clone_instruction p labs)
        (inl_restore_interior opening a mids closing r))
Proof
  strip_tac >>
  drule_all inl_restore_window_interior_ordinary >>
  simp[inl_restore_interior_def, EVERY_APPEND, EVERY_FLAT, EVERY_MAP] >> strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
   EVERY (\bb. MEM bb fn.fn_blocks) mids /\
   a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
   (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
   (EL r closing.bb_instructions).inst_opcode = SETFMP` by
     fs[extend_restore_ok_def, LET_THM] >>
  `EVERY (\i. ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP)
      (EL a opening.bb_instructions :: DROP (SUC a) opening.bb_instructions)` by
    simp[is_param_opcode_def] >>
  `EVERY (\i. ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP)
      (TAKE r closing.bb_instructions ++ [EL r closing.bb_instructions])` by
    simp[is_param_opcode_def, EVERY_APPEND] >>
  `opening.bb_instructions = TAKE a opening.bb_instructions ++
     (EL a opening.bb_instructions :: DROP (SUC a) opening.bb_instructions) ++ []` by
    metis_tac[rich_listTheory.TAKE_DROP_SUC, APPEND, APPEND_NIL, APPEND_ASSOC] >>
  `closing.bb_instructions = [] ++
     (TAKE r closing.bb_instructions ++ [EL r closing.bb_instructions]) ++ DROP (SUC r) closing.bb_instructions` by
    metis_tac[rich_listTheory.TAKE_DROP_SUC, APPEND, APPEND_ASSOC] >>
  `inline_da_clone_layout p labs args outs ret opening (dest opening) /\
   inline_da_clone_layout p labs args outs ret closing (dest closing)` by metis_tac[] >>
  mp_tac (Q.INST [`bb` |-> `opening`, `tb` |-> `(dest : basic_block -> basic_block) opening`,
    `pre` |-> `TAKE a opening.bb_instructions`,
    `seg` |-> `EL a opening.bb_instructions :: DROP (SUC a) opening.bb_instructions`,
    `post` |-> `[]:instruction list`] inl_restore_clone_segment_split) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `opening.bb_instructions = _` kall_tac >>
  rename1 `(dest opening).bb_instructions = opre ++ oseg ++ opost` >>
  mp_tac (Q.INST [`bb` |-> `closing`, `tb` |-> `(dest : basic_block -> basic_block) closing`,
    `pre` |-> `[]:instruction list`,
    `seg` |-> `TAKE r closing.bb_instructions ++ [EL r closing.bb_instructions]`,
    `post` |-> `DROP (SUC r) closing.bb_instructions`] inl_restore_clone_segment_split) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `closing.bb_instructions = _` kall_tac >>
  rename1 `(dest closing).bb_instructions = cpre ++ cseg ++ cpost` >>
  `!bb. MEM bb mids ==> MAP inline_inst_fields (dest bb).bb_instructions =
      MAP inline_inst_fields (MAP (clone_instruction p labs) bb.bb_instructions)` by
    (rpt strip_tac >>
     `inline_da_clone_layout p labs args outs ret bb (dest bb)` by
       (fs[EVERY_MEM] >> metis_tac[]) >>
     `rewrite_inline_insts args outs ret (MAP (clone_instruction p labs) bb.bb_instructions) 0 =
        (MAP (clone_instruction p labs) bb.bb_instructions,0)` by
       (irule inl_restore_interior_rewrite >> fs[EVERY_MEM, EVERY_MAP, clone_instruction_def] >> metis_tac[]) >>
     fs[inline_da_clone_layout_def]) >>
  Cases_on `oseg` >> fs[rewrite_inline_insts_def] >>
  rename1 `(dest opening).bb_instructions = opre ++ [h] ++ osuffix` >>
  `LENGTH cseg = SUC r` by
    (qpat_x_assum `MAP inline_inst_fields cseg = _`
      (mp_tac o Q.AP_TERM `LENGTH`) >> simp[LENGTH_TAKE_EQ]) >>
  `MAP inline_inst_fields (TAKE r cseg) =
    MAP inline_inst_fields (MAP (clone_instruction p labs) (TAKE r closing.bb_instructions))` by
    (qpat_assum `MAP inline_inst_fields cseg = _`
      (mp_tac o Q.AP_TERM `TAKE r`) >>
     simp[GSYM MAP_TAKE, MAP_APPEND, LENGTH_TAKE_EQ, TAKE_APPEND1, TAKE_TAKE]) >>
  `inline_inst_fields (EL r cseg) =
     inline_inst_fields (clone_instruction p labs (EL r closing.bb_instructions))` by
    (qpat_assum `MAP inline_inst_fields cseg = _`
      (mp_tac o Q.AP_TERM `EL r`) >> simp[EL_MAP, EL_APPEND_EQN, LENGTH_TAKE_EQ]) >>
  qexists_tac `LENGTH opre` >>
  simp[inl_restore_interior_def, MAP_APPEND, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF,
       EL_APPEND_EQN, TAKE_APPEND1, DROP_APPEND, ADD1, DROP_LENGTH_TOO_LONG, LESS_EQ_ADD] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem inl_restore_clone_fields_origin[local]:
  MAP inline_inst_fields dst = MAP inline_inst_fields (MAP (clone_instruction p labs) src) /\ MEM i dst ==>
  ?j. MEM j src /\ i.inst_opcode = j.inst_opcode /\
      i.inst_operands = MAP (clone_operand p labs) j.inst_operands /\
      i.inst_outputs = MAP (STRCAT p) j.inst_outputs
Proof
  strip_tac >>
  `MEM (inline_inst_fields i) (MAP inline_inst_fields dst)` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `MAP inline_inst_fields dst = _` (fn th =>
    qpat_x_assum `MEM (inline_inst_fields i) (MAP inline_inst_fields dst)`
      (mp_tac o REWRITE_RULE [th])) >>
  simp[MEM_MAP, MAP_MAP_o, combinTheory.o_DEF, inline_inst_fields_def, clone_instruction_def] >>
  strip_tac >> gvs[ETA_THM] >> metis_tac[]
QED

Theorem inl_restore_clone_multiblock_window:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\ opening <> closing /\
  param_layout_ok fn /\ dest opening <> dest closing /\
  (!bb. MEM bb fn.fn_blocks ==> MEM (dest bb) out.fn_blocks /\
       inline_da_clone_layout p labs args outs ret bb (dest bb)) /\
  EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) out.fn_blocks /\
  inl_restore_cfg_region out.fn_blocks (dest opening) (MAP dest mids) (dest closing) ==>
  ?ta.
    inline_inst_fields (EL ta (dest opening).bb_instructions) =
      inline_inst_fields (clone_instruction p labs (EL a opening.bb_instructions)) /\
    inline_inst_fields (EL r (dest closing).bb_instructions) =
      inline_inst_fields (clone_instruction p labs (EL r closing.bb_instructions)) /\
    MAP inline_inst_fields (inl_restore_interior (dest opening) ta (MAP dest mids) (dest closing) r) =
      MAP inline_inst_fields (MAP (clone_instruction p labs)
        (inl_restore_interior opening a mids closing r)) /\
    extend_restore_ok out.fn_blocks (dest opening) ta (MAP dest mids) (dest closing) r
Proof
  strip_tac >>
  `!bb. MEM bb fn.fn_blocks ==> inline_da_clone_layout p labs args outs ret bb (dest bb)` by metis_tac[] >>
  drule_all inl_restore_clone_multiblock_layout >> strip_tac >>
  `MEM (dest opening) out.fn_blocks /\ MEM (dest closing) out.fn_blocks /\
   EVERY (\bb. MEM bb out.fn_blocks) (MAP dest mids)` by
    (fs[extend_restore_ok_def, EVERY_MEM, EVERY_MAP] >> metis_tac[]) >>
  qexists_tac `ta` >> asm_rewrite_tac[] >>
  mp_tac (Q.INST [`bbs` |-> `out.fn_blocks`,
    `opening` |-> `(dest : basic_block -> basic_block) opening`,
    `closing` |-> `(dest : basic_block -> basic_block) closing`,
    `mids` |-> `MAP (dest : basic_block -> basic_block) mids`, `a` |-> `ta:num`]
    inl_restore_window_cfg) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => REWRITE_TAC[th]) >>
  ASM_REWRITE_TAC [] >>
  `?v. (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL a opening.bb_instructions).inst_outputs = [v] /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP /\
    (EL r closing.bb_instructions).inst_operands = [Var v] /\
    EVERY (\i. ~MEM v i.inst_outputs /\ ~MEM i.inst_opcode
      [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
       INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI])
      (inl_restore_interior opening a mids closing r)` by
    (fs[extend_restore_ok_def, LET_THM, inl_restore_interior_def] >> metis_tac[]) >>
  qexists_tac `STRCAT p v` >>
  fs[inline_inst_fields_def, clone_instruction_def, clone_operand_def] >>
  simp[EVERY_MEM] >> gen_tac >> disch_tac >>
  drule_all inl_restore_clone_fields_origin >> strip_tac >>
  qpat_x_assum `EVERY (\i. ~MEM v i.inst_outputs /\ _) _`
    (qspec_then `j` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  simp[MEM_MAP, stringTheory.STRCAT_11]
QED

Theorem inl_restore_window_no_clone_returns[local]:
  wf_function fn /\ param_layout_ok fn /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\ opening <> closing ==>
  !bb. bb = opening \/ MEM bb mids ==> ~inline_cfg_returns bb
Proof
  strip_tac >>
  drule_all inl_restore_window_interior_ordinary >>
  simp[inl_restore_interior_def, EVERY_APPEND, EVERY_MAP, EVERY_FLAT, EVERY_MEM] >> strip_tac >>
  `MEM opening fn.fn_blocks /\ a < LENGTH opening.bb_instructions /\
     (EL a opening.bb_instructions).inst_opcode = DALLOCA` by
    fs[extend_restore_ok_def, LET_THM] >>
  `bb_well_formed opening` by fs[wf_function_def, EVERY_MEM] >>
  `SUC a < LENGTH opening.bb_instructions` by
    (fs[bb_well_formed_def] >>
     CCONTR_TAC >>
     `a = PRE (LENGTH opening.bb_instructions)` by decide_tac >>
     gvs[GSYM LAST_EL, is_terminator_def]) >>
  `opening.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `MEM (LAST opening.bb_instructions) (DROP (SUC a) opening.bb_instructions)` by
    (simp[MEM_EL] >>
     qexists_tac `PRE (LENGTH opening.bb_instructions) - SUC a` >>
     simp[EL_DROP, LAST_EL] >>
     decide_tac) >>
  rw[inline_cfg_returns_def]
  >- (qpat_x_assum `!i. _ ==> ~is_param_opcode i.inst_opcode /\ _`
        (qspec_then `LAST bb.bb_instructions` mp_tac) >> simp[]) >>
  Cases_on `bb.bb_instructions = []` >> simp[] >>
  `MEM (LAST bb.bb_instructions) (FLAT (MAP (\bb. bb.bb_instructions) mids))` by
    (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[LAST_MEM]) >>
  qpat_x_assum `!i. _ ==> ~is_param_opcode i.inst_opcode /\ _`
    (qspec_then `LAST bb.bb_instructions` mp_tac) >> simp[]
QED

Theorem inl_restore_clone_multiblock_region:
  inline_cfg_namespace caller callee cut ret p (HD callee.fn_blocks).bb_label /\
  inline_cfg_edges caller callee out cut ret p (HD callee.fn_blocks).bb_label
    (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
  wf_function callee /\ wf_function caller /\ wf_function out /\
  fn_entry_label out = fn_entry_label caller /\
  param_layout_ok callee /\
  extend_restore_ok callee.fn_blocks opening a mids closing r /\ opening <> closing /\
  inl_restore_cfg_region callee.fn_blocks opening mids closing /\
  (!bb. MEM bb callee.fn_blocks ==>
    MEM (dest bb) out.fn_blocks /\ (dest bb).bb_label = STRCAT p bb.bb_label) ==>
  inl_restore_cfg_region out.fn_blocks (dest opening) (MAP dest mids) (dest closing)
Proof
  strip_tac >>
  `MEM opening callee.fn_blocks /\ MEM closing callee.fn_blocks /\
    EVERY (\bb. MEM bb callee.fn_blocks) mids` by fs[extend_restore_ok_def] >>
  `ALL_DISTINCT (fn_labels callee) /\ ALL_DISTINCT (fn_labels out) /\
    out.fn_blocks <> [] /\ caller.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `(HD out.fn_blocks).bb_label = (HD caller.fn_blocks).bb_label` by
    (Cases_on `out.fn_blocks` >> Cases_on `caller.fn_blocks` >>
     fs[fn_entry_label_def, entry_block_def]) >>
  `MEM ((HD caller.fn_blocks).bb_label) (fn_labels caller)` by
    (irule inline_da_block_label >> Cases_on `caller.fn_blocks` >> fs[]) >>
  `MEM (dest opening) out.fn_blocks /\ MEM (dest closing) out.fn_blocks /\
    EVERY (\bb. MEM bb out.fn_blocks) (MAP dest mids)` by
    (fs[EVERY_MAP, EVERY_MEM] >> metis_tac[]) >>
  `!bb. bb = opening \/ MEM bb mids ==> ~inline_cfg_returns bb` by
    metis_tac[inl_restore_window_no_clone_returns] >>
  mp_tac (Q.INST [`fn` |-> `callee:ir_function`] inl_restore_cfg_region_by_label) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => qpat_x_assum `inl_restore_cfg_region callee.fn_blocks _ _ _`
    (strip_assume_tac o REWRITE_RULE [th])) >>
  `MAP (\bb. (dest bb).bb_label) mids = MAP (\bb. STRCAT p bb.bb_label) mids` by
    (irule MAP_CONG >> fs[EVERY_MEM] >> metis_tac[]) >>
  `(dest opening).bb_label = STRCAT p opening.bb_label /\
    (dest closing).bb_label = STRCAT p closing.bb_label` by metis_tac[] >>
  qabbrev_tac `middle_labels = set (MAP (\bb. bb.bb_label) mids)` >>
  qabbrev_tac `targets = closing.bb_label INSERT middle_labels` >>
  `opening.bb_label IN set (fn_labels callee) /\ middle_labels SUBSET set (fn_labels callee) /\
    targets SUBSET set (fn_labels callee)` by
    (fs[Abbr `targets`, Abbr `middle_labels`, SUBSET_DEF, EVERY_MEM, MEM_MAP] >>
     metis_tac[inline_da_block_label]) >>
  `!l. l = opening.bb_label \/ l IN middle_labels ==>
     ~(?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb)` by
    (simp[Abbr `middle_labels`, MEM_MAP] >> rpt strip_tac >>
     drule simplifyCfgDefsTheory.lookup_block_member_label >>
     strip_tac >> fs[EVERY_MEM] >> metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block]) >>
  `!u d. fn_cfg_edge out u d ==>
     (d IN IMAGE (STRCAT p) targets <=> u = STRCAT p opening.bb_label \/ u IN IMAGE (STRCAT p) middle_labels)` by
    (mp_tac (Q.INST [`opening_label` |-> `opening.bb_label`, `middle_set` |-> `middle_labels:string -> bool`,
       `callee_entry` |-> `(HD callee.fn_blocks).bb_label`,
       `exit_pred` |-> `\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb`]
       inl_restore_callee_region_edges) >>
     impl_tac >- (simp[] >> metis_tac[]) >> simp[]) >>
  `set (MAP (\bb. STRCAT p bb.bb_label) mids) = IMAGE (STRCAT p) middle_labels` by
    simp[Abbr `middle_labels`, EXTENSION, IN_IMAGE, MEM_MAP, PULL_EXISTS] >>
  `(dest closing).bb_label INSERT set (MAP (\b. b.bb_label) (MAP dest mids)) =
    IMAGE (STRCAT p) targets` by
    simp[MAP_MAP_o, combinTheory.o_DEF, Abbr `targets`] >>
  `(HD out.fn_blocks).bb_label NOTIN IMAGE (STRCAT p) targets` by
    (fs[inline_cfg_namespace_def, IN_IMAGE, SUBSET_DEF] >> metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `out:ir_function`,
    `opening` |-> `(dest : basic_block -> basic_block) opening`,
    `closing` |-> `(dest : basic_block -> basic_block) closing`,
    `mids` |-> `MAP (dest : basic_block -> basic_block) mids`] inl_restore_cfg_region_by_label) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => REWRITE_TAC[th]) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, GSYM IMAGE_INSERT] >>
  fs[Abbr `targets`, IN_IMAGE, stringTheory.STRCAT_11] >>
  metis_tac[]
QED

Theorem inl_restore_window_block_shape[local]:
  wf_function fn /\ fn_inst_wf fn /\ EVERY inst_shape_ok (fn_insts fn) ==>
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) fn.fn_blocks
Proof
  rw[wf_function_def, EVERY_MEM, fn_inst_wf_def] >>
  `bb_well_formed bb` by metis_tac[] >> simp[] >>
  `MEM (LAST bb.bb_instructions) bb.bb_instructions` by
    metis_tac[bb_well_formed_def, LAST_MEM] >>
  `MEM (LAST bb.bb_instructions) (fn_insts fn)` by
    metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM] >>
  irule inl_restore_targets_label_positions >>
  fs[inst_shape_ok_def] >> metis_tac[label_positions_ok_scfg_label_positions]
QED

Theorem inl_restore_splice_cfg[local]:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  ?b i.
    find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
    inline_cfg_namespace caller callee (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (inline_prefix ist.is_inline_count) (HD callee.fn_blocks).bb_label /\
    inline_cfg_edges caller callee out (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (inline_prefix ist.is_inline_count) (HD callee.fn_blocks).bb_label
      (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
    fn_entry_label out = fn_entry_label caller /\
    wf_function caller /\ wf_function callee /\ ALL_DISTINCT (fn_labels out) /\
    oEL b caller.fn_blocks = SOME (EL b caller.fn_blocks) /\
    i + 1 < LENGTH (EL b caller.fn_blocks).bb_instructions /\
    (EL i (EL b caller.fn_blocks).bb_instructions).inst_opcode = INVOKE /\
    ~MEM (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (fn_labels caller) /\
    out = fix_inline_phis (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      <|bb_label := return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter;
        bb_instructions := DROP (SUC i) (EL b caller.fn_blocks).bb_instructions|>
      (SND (inline_call_site (inline_prefix ist.is_inline_count)
        (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
        ist.is_next_inst_id caller callee b i))
Proof
  strip_tac >>
  drule_all inline_one_site_cfg_transport >> strip_tac >>
  `wf_function caller /\ wf_function callee` by
    (fs[inliner_shape_ok_def, reachable_ctx_def, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `!fn. MEM fn (reachable_ctx C).ctx_functions ==>
    EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
      ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label) fn.fn_blocks` by
    (fs[inliner_site_fresh_def, fn_labels_def, EVERY_MAP, combinTheory.o_DEF,
      EVERY_MEM, MEM_MAP, Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[]) >>
  `EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
      ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label) caller.fn_blocks /\
    EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
      ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label) callee.fn_blocks` by
    metis_tac[] >>
  drule_all inline_cfg_find_site >> strip_tac >>
  qexistsl_tac [`b`, `i`] >> asm_rewrite_tac[]
QED

Theorem inl_restore_clone_splice_layout[local]:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  ?dest b i.
    find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
    inline_cfg_namespace caller callee (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (inline_prefix ist.is_inline_count) (HD callee.fn_blocks).bb_label /\
    inline_cfg_edges caller callee out (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (inline_prefix ist.is_inline_count) (HD callee.fn_blocks).bb_label
      (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
    fn_entry_label out = fn_entry_label caller /\
    !bb. MEM bb callee.fn_blocks ==>
      MEM (dest bb) out.fn_blocks /\
      inline_da_clone_layout (inline_prefix ist.is_inline_count) (fn_labels callee)
        (rotate_invoke_ops (EL i (EL b caller.fn_blocks).bb_instructions).inst_operands)
        (EL i (EL b caller.fn_blocks).bb_instructions).inst_outputs
        (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
        bb (dest bb)
Proof
  strip_tac >> drule_all inl_restore_splice_cfg >> strip_tac >>
  qabbrev_tac `prefix = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `ret_label = return_block_label prefix ist.is_label_counter` >>
  mp_tac (Q.INST [
    `split` |-> `EL b caller.fn_blocks`,
    `p` |-> `prefix:string`, `r` |-> `ret_label:string`,
    `ce` |-> `(HD callee.fn_blocks).bb_label`, `n` |-> `ist.is_next_inst_id`,
    `raw` |-> `SND (inline_call_site prefix ret_label ist.is_next_inst_id caller callee b i)`]
    inline_da_layout_indexed) >>
  impl_tac >- (qunabbrev_tac `ret_label` >> qunabbrev_tac `prefix` >> simp[]) >>
  strip_tac >>
  qunabbrev_tac `ret_label` >> qunabbrev_tac `prefix` >>
  qpat_x_assum `out = fix_inline_phis _ _ _ _` kall_tac >>
  qexistsl_tac [
    `\bb. THE (lookup_block (STRCAT (inline_prefix ist.is_inline_count) bb.bb_label) out.fn_blocks)`,
    `b`, `i`] >> asm_rewrite_tac[] >> rpt strip_tac >>
  qpat_x_assum `!bb. MEM bb callee.fn_blocks ==> _` drule >> strip_tac >>
  `tb.bb_label = STRCAT (inline_prefix ist.is_inline_count) bb.bb_label` by
    fs[inline_da_clone_layout_def] >>
  `lookup_block (STRCAT (inline_prefix ist.is_inline_count) bb.bb_label) out.fn_blocks = SOME tb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def] >>
  simp[]
QED

Theorem inl_restore_splice_callee_window:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  extend_restore_ok callee.fn_blocks opening a mids closing r ==>
  ?topening ta tmids tclosing tr.
    extend_restore_ok out.fn_blocks topening ta tmids tclosing tr /\
    topening.bb_label = STRCAT (inline_prefix ist.is_inline_count) opening.bb_label /\
    tclosing.bb_label = STRCAT (inline_prefix ist.is_inline_count) closing.bb_label /\
    MAP (\bb. bb.bb_label) tmids =
      MAP (\bb. STRCAT (inline_prefix ist.is_inline_count) bb.bb_label) mids
    /\ inline_inst_fields (EL ta topening.bb_instructions) =
         inline_inst_fields (clone_instruction (inline_prefix ist.is_inline_count)
           (fn_labels callee) (EL a opening.bb_instructions))
    /\ inline_inst_fields (EL tr tclosing.bb_instructions) =
         inline_inst_fields (clone_instruction (inline_prefix ist.is_inline_count)
           (fn_labels callee) (EL r closing.bb_instructions))
    /\ MAP inline_inst_fields (inl_restore_interior topening ta tmids tclosing tr) =
         MAP inline_inst_fields (MAP (clone_instruction (inline_prefix ist.is_inline_count) (fn_labels callee))
           (inl_restore_interior opening a mids closing r))
Proof
  strip_tac >>
  drule_all inl_restore_clone_splice_layout >> strip_tac >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  `o1_fn_shape (reachable_ctx C) callee /\ param_layout_ok callee /\
    wf_function caller` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
  `wf_function callee /\ fn_inst_wf callee /\ EVERY inst_shape_ok (fn_insts callee)` by
    fs[o1_fn_shape_def, fn_shape_ok_def] >>
  `MEM opening callee.fn_blocks /\ MEM closing callee.fn_blocks /\
    EVERY (\bb. MEM bb callee.fn_blocks) mids /\
    a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  `!bb. MEM bb callee.fn_blocks ==>
    MEM (dest bb) out.fn_blocks /\
    (dest bb).bb_label = STRCAT (inline_prefix ist.is_inline_count) bb.bb_label` by
    (rpt strip_tac >> first_x_assum drule >> simp[inline_da_clone_layout_def]) >>
  `MEM (dest opening) out.fn_blocks /\ MEM (dest closing) out.fn_blocks /\
    (dest opening).bb_label = STRCAT (inline_prefix ist.is_inline_count) opening.bb_label /\
    (dest closing).bb_label = STRCAT (inline_prefix ist.is_inline_count) closing.bb_label` by
    metis_tac[] >>
  `MAP (\bb. bb.bb_label) (MAP dest mids) =
    MAP (\bb. STRCAT (inline_prefix ist.is_inline_count) bb.bb_label) mids` by
    (simp[MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >> fs[EVERY_MEM]) >>
  Cases_on `opening = closing`
  >- (`mids = []` by fs[extend_restore_ok_def, LET_THM] >> gvs[] >>
      mp_tac (Q.INST [
        `fn` |-> `callee:ir_function`, `bb` |-> `closing:basic_block`,
        `tb` |-> `(dest : basic_block -> basic_block) closing`, `tbs` |-> `out.fn_blocks`,
        `p` |-> `inline_prefix ist.is_inline_count`, `labs` |-> `fn_labels callee`,
        `args` |-> `rotate_invoke_ops (EL i (EL b caller.fn_blocks).bb_instructions).inst_operands`,
        `outs` |-> `(EL i (EL b caller.fn_blocks).bb_instructions).inst_outputs`,
        `ret` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`]
        inl_restore_clone_same_block_window) >>
      impl_tac >- simp[] >> strip_tac >>
      qexistsl_tac [`dest closing`, `ta`, `dest closing`, `tr`] >> simp[]) >>
  `inl_restore_cfg_region callee.fn_blocks opening mids closing` by
    (`EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
      get_successors (LAST bb.bb_instructions)) callee.fn_blocks` by
       metis_tac[inl_restore_window_block_shape] >>
     mp_tac (Q.INST [`bbs` |-> `callee.fn_blocks`, `a` |-> `a:num`,
       `r` |-> `r:num`, `opening` |-> `opening:basic_block`,
       `closing` |-> `closing:basic_block`, `mids` |-> `mids:basic_block list`]
       inl_restore_window_cfg) >> fs[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `inl_restore_cfg_region out.fn_blocks (dest opening) (MAP dest mids) (dest closing)` by
    (mp_tac (Q.INST [`cut` |-> `(EL b caller.fn_blocks).bb_label`,
      `ret` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`,
      `p` |-> `inline_prefix ist.is_inline_count`] inl_restore_clone_multiblock_region) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) out.fn_blocks` by
    metis_tac[inl_restore_window_block_shape] >>
  `opening.bb_label <> closing.bb_label` by
    (fs[wf_function_def] >> metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block]) >>
  `dest opening <> dest closing` by metis_tac[stringTheory.STRCAT_11] >>
  `!bb. MEM bb callee.fn_blocks ==> MEM (dest bb) out.fn_blocks /\
    inline_da_clone_layout (inline_prefix ist.is_inline_count) (fn_labels callee)
      (rotate_invoke_ops (EL i (EL b caller.fn_blocks).bb_instructions).inst_operands)
      (EL i (EL b caller.fn_blocks).bb_instructions).inst_outputs
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      bb (dest bb)` by metis_tac[] >>
  drule_all inl_restore_clone_multiblock_window >> strip_tac >>
  qexistsl_tac [`dest opening`, `ta`, `MAP dest mids`, `dest closing`, `r`] >> simp[]
QED

Theorem inl_restore_invoke_outside_window:
  extend_restore_ok bbs opening a mids closing r /\
  i < LENGTH split.bb_instructions /\ (EL i split.bb_instructions).inst_opcode = INVOKE ==>
  ~MEM split mids /\
  (opening = closing /\ split = opening ==> i < a \/ r < i) /\
  (opening <> closing /\ split = opening ==> i < a) /\
  (opening <> closing /\ split = closing ==> r < i)
Proof
  strip_tac >>
  `a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
    (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP /\
    EVERY (\inst. inst.inst_opcode <> INVOKE) (inl_restore_interior opening a mids closing r)` by
    (fs[extend_restore_ok_def, LET_THM, inl_restore_interior_def, EVERY_MEM] >>
     metis_tac[]) >>
  `!inst. MEM inst (inl_restore_interior opening a mids closing r) ==> inst.inst_opcode <> INVOKE` by
    fs[EVERY_MEM] >>
  Cases_on `opening = closing`
  >- (`mids = []` by fs[extend_restore_ok_def, LET_THM] >> gvs[] >>
      Cases_on `split = closing` >> gvs[] >>
      Cases_on `i < a \/ r < i` >> gvs[] >>
      `i <> a /\ i <> r` by (rpt strip_tac >> gvs[]) >>
      `a < i /\ i < r` by decide_tac >>
      `MEM (EL i closing.bb_instructions) (inl_restore_interior closing a [] closing r)` by
        (simp[inl_restore_interior_def, MEM_EL] >>
         qexists_tac `i - SUC a` >>
         simp[EL_TAKE, EL_DROP, LENGTH_TAKE_EQ, LENGTH_DROP, MIN_DEF] >> decide_tac) >>
      metis_tac[]) >>
  qpat_x_assum `!inst. MEM inst _ ==> _` mp_tac >>
  simp[inl_restore_interior_def, MEM_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  strip_tac >>
  rpt conj_tac
  >- metis_tac[EL_MEM] >>
  strip_tac >> gvs[] >> CCONTR_TAC
  >- (`a < i` by (`a <= i` by decide_tac >> Cases_on `a = i` >> gvs[]) >>
      `MEM (EL i opening.bb_instructions) (DROP (SUC a) opening.bb_instructions)` by
        (simp[MEM_EL] >> qexists_tac `i - SUC a` >> simp[EL_DROP] >> decide_tac) >>
      metis_tac[]) >>
  `i < r` by (`i <= r` by decide_tac >> Cases_on `i = r` >> gvs[]) >>
  `MEM (EL i closing.bb_instructions) (TAKE r closing.bb_instructions)` by
    (simp[MEM_EL, LENGTH_TAKE_EQ] >> qexists_tac `i` >> simp[EL_TAKE, MIN_DEF]) >>
  metis_tac[]
QED

Definition inl_restore_caller_slice_def:
  inl_restore_caller_slice tb xs <=>
    LENGTH tb.bb_instructions = LENGTH xs /\
    !j. j < LENGTH xs ==>
      inline_ptr_fields (EL j tb.bb_instructions) = inline_ptr_fields (EL j xs) /\
      ((EL j xs).inst_opcode <> PHI ==> EL j tb.bb_instructions = EL j xs)
End

Theorem inl_restore_fix_phi_slice[local]:
  MEM bb raw.fn_blocks ==>
  ?tb. MEM tb (fix_inline_phis cut ret rb raw).fn_blocks /\
       tb.bb_label = bb.bb_label /\
       inl_restore_caller_slice tb bb.bb_instructions
Proof
  strip_tac >>
  qabbrev_tac `fix = \inst. if inst.inst_opcode <> PHI then inst
                            else cfgTransform$subst_label_inst cut ret inst` >>
  qabbrev_tac `repair = \bb. if MEM bb.bb_label (bb_succs rb) then
       bb with bb_instructions := MAP fix bb.bb_instructions else bb` >>
  qexists_tac `repair bb` >> conj_tac
  >- (simp[fix_inline_phis_def, Abbr `repair`, Abbr `fix`, MEM_MAP] >> metis_tac[]) >>
  Cases_on `MEM bb.bb_label (bb_succs rb)` >>
  simp[Abbr `repair`, Abbr `fix`, inl_restore_caller_slice_def, EL_MAP] >>
  rpt strip_tac >> Cases_on `(EL j bb.bb_instructions).inst_opcode = PHI` >>
  gvs[inline_ptr_fields_def, cfgTransformTheory.subst_label_inst_def] >>
  qabbrev_tac `ops = (EL j bb.bb_instructions).inst_operands` >>
  pop_assum kall_tac >> Induct_on `ops` >> simp[] >>
  Cases_on `h` >> simp[cfgTransformTheory.subst_label_op_def] >> Cases_on `s = cut` >> simp[]
QED

Theorem inl_restore_raw_caller_parts[local]:
  oEL b caller.fn_blocks = SOME split /\ wf_function caller /\
  ~MEM ret (fn_labels caller) ==>
  ?cp cont jump.
    MEM cp (SND (inline_call_site p ret n caller callee b i)).fn_blocks /\
    MEM cont (SND (inline_call_site p ret n caller callee b i)).fn_blocks /\
    cp.bb_label = split.bb_label /\ cont.bb_label = ret /\
    cp.bb_instructions = TAKE i split.bb_instructions ++ [jump] /\
    cont.bb_instructions = DROP (SUC i) split.bb_instructions /\
    jump.inst_opcode = JMP /\
    (!v. ~MEM (Var v) jump.inst_operands) /\
    !bb. MEM bb caller.fn_blocks /\ bb <> split ==>
         MEM bb (SND (inline_call_site p ret n caller callee b i)).fn_blocks
Proof
  strip_tac >>
  mp_tac (Q.INST [`bb` |-> `split:basic_block`, `r` |-> `ret:string`]
    inline_call_site_index_call) >> simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `SOME (split with bb_instructions := TAKE i split.bb_instructions ++ [jump])` >>
  mp_tac (Q.INST [`bb` |-> `split:basic_block`, `r` |-> `ret:string`]
    inline_call_site_lookup_return) >> simp[] >> strip_tac >>
  qexistsl_tac [`split with bb_instructions := TAKE i split.bb_instructions ++ [jump]`,
      `<|bb_label := ret; bb_instructions := DROP (SUC i) split.bb_instructions|>`, `jump`] >>
  simp[Abbr `jump`] >>
  conj_tac >- (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  conj_tac >- metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  rpt strip_tac >>
  `MEM split caller.fn_blocks /\ ALL_DISTINCT (fn_labels caller)` by
    (fs[wf_function_def, oEL_THM] >> metis_tac[EL_MEM]) >>
  `bb.bb_label <> split.bb_label` by
    metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
  `lookup_block bb.bb_label caller.fn_blocks = SOME bb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def] >>
  `lookup_block bb.bb_label (SND (inline_call_site p ret n caller callee b i)).fn_blocks = SOME bb` by
    metis_tac[inline_call_site_lookup_other] >>
  metis_tac[simplifyCfgDefsTheory.lookup_block_member_label]
QED

Theorem inl_restore_caller_parts[local]:
  oEL b caller.fn_blocks = SOME split /\ wf_function caller /\
  ~MEM ret (fn_labels caller) /\
  out = fix_inline_phis split.bb_label ret
    <|bb_label := ret; bb_instructions := DROP (SUC i) split.bb_instructions|>
    (SND (inline_call_site p ret n caller callee b i)) ==>
  ?cp cont jump. MEM cp out.fn_blocks /\ MEM cont out.fn_blocks /\
    cp.bb_label = split.bb_label /\ cont.bb_label = ret /\
    jump.inst_opcode = JMP /\ (!v. ~MEM (Var v) jump.inst_operands) /\
    inl_restore_caller_slice cp (TAKE i split.bb_instructions ++ [jump]) /\
    inl_restore_caller_slice cont (DROP (SUC i) split.bb_instructions) /\
    !bb. MEM bb caller.fn_blocks /\ bb <> split ==>
      ?tb. MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
           inl_restore_caller_slice tb bb.bb_instructions
Proof
  strip_tac >>
  mp_tac (Q.INST [`p` |-> `p:string`, `n` |-> `n:num`, `i` |-> `i:num`,
    `callee` |-> `callee:ir_function`] inl_restore_raw_caller_parts) >>
  impl_tac >- simp[] >> strip_tac >>
  qabbrev_tac `raw = SND (inline_call_site p ret n caller callee b i)` >>
  qabbrev_tac `rb = <|bb_label := ret; bb_instructions := DROP (SUC i) split.bb_instructions|>` >>
  `!bb. MEM bb raw.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
      tb.bb_label = bb.bb_label /\ inl_restore_caller_slice tb bb.bb_instructions` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`cut` |-> `split.bb_label`] inl_restore_fix_phi_slice) >>
     simp[]) >>
  qpat_x_assum `out = _` kall_tac >>
  metis_tac[]
QED

Theorem inl_restore_caller_slice_segment[local]:
  inl_restore_caller_slice tb xs /\ k + n <= LENGTH xs /\
  EVERY (\inst. inst.inst_opcode <> PHI) (TAKE n (DROP k xs)) ==>
  TAKE n (DROP k tb.bb_instructions) = TAKE n (DROP k xs)
Proof
  simp[inl_restore_caller_slice_def, EVERY_MEM, MEM_EL, LENGTH_TAKE_EQ, MIN_DEF] >>
  rpt strip_tac >> irule LIST_EQ >>
  `n <= LENGTH xs - k` by decide_tac >>
  simp[LENGTH_TAKE_EQ, LENGTH_DROP, MIN_DEF, EL_TAKE, EL_DROP] >>
  rpt strip_tac >>
  `k + x < LENGTH xs` by decide_tac >>
  qpat_x_assum `!j. j < LENGTH xs ==> _` (qspec_then `k+x` mp_tac) >>
  qpat_x_assum `!inst. _ ==> _`
    (qspec_then `EL (k+x) xs` mp_tac) >>
  simp[LENGTH_TAKE_EQ, LENGTH_DROP, MIN_DEF, EL_TAKE, EL_DROP] >>
  strip_tac >> strip_tac >> first_x_assum irule >> first_x_assum irule >>
  qexists_tac `x` >> simp[EL_TAKE, EL_DROP]
QED

Theorem inl_restore_caller_slice_take[local]:
  i < LENGTH xs /\ k + n <= i ==>
  TAKE n (DROP k (TAKE i xs ++ [jump])) = TAKE n (DROP k xs)
Proof
  strip_tac >>
  irule LIST_EQ >> simp[LENGTH_TAKE_EQ, LENGTH_TAKE, LENGTH_DROP, MIN_DEF] >>
  rpt strip_tac >> simp[EL_TAKE, EL_DROP, EL_APPEND_EQN] >>
  `k + x < i` by decide_tac >> simp[EL_TAKE]
QED

Theorem inl_restore_caller_transfer_slice[local]:
  MEM bb caller.fn_blocks /\
  MEM (callpre:basic_block) out.fn_blocks /\ MEM cont out.fn_blocks /\
  callpre.bb_label = split.bb_label /\ cont.bb_label = ret /\
  inl_restore_caller_slice callpre (TAKE i split.bb_instructions ++ [jump]) /\
  inl_restore_caller_slice cont (DROP (SUC i) split.bb_instructions) /\
  (!sb. MEM sb caller.fn_blocks /\ sb <> split ==>
    ?tb. MEM tb out.fn_blocks /\ tb.bb_label = sb.bb_label /\
         inl_restore_caller_slice tb sb.bb_instructions) /\
  i < LENGTH split.bb_instructions /\
  lo + n <= LENGTH bb.bb_instructions /\ (bb = split ==> lo + n <= i \/ i < lo) /\
  EVERY (\inst. inst.inst_opcode <> PHI) (TAKE n (DROP lo bb.bb_instructions)) ==>
  ?tb k. MEM tb out.fn_blocks /\
    k + n <= LENGTH tb.bb_instructions /\
    TAKE n (DROP k tb.bb_instructions) = TAKE n (DROP lo bb.bb_instructions) /\
    tb.bb_label = (if bb = split /\ i < lo then ret else bb.bb_label) /\
    (lo = 0 ==> k = 0) /\
    (lo + n = LENGTH bb.bb_instructions ==> k + n = LENGTH tb.bb_instructions)
Proof
  strip_tac >>
  Cases_on `bb = split`
  >- (Cases_on `i < lo`
      >- (qexistsl_tac [`cont`, `lo - SUC i`] >>
          gvs[inl_restore_caller_slice_def] >>
          `lo - SUC i + SUC i = lo /\ lo - SUC i + n <= LENGTH bb.bb_instructions - SUC i` by
            decide_tac >>
          simp[] >>
          mp_tac (Q.INST [`tb` |-> `cont:basic_block`,
            `xs` |-> `DROP (SUC i) bb.bb_instructions`, `k` |-> `lo - SUC i`]
             inl_restore_caller_slice_segment) >>
          simp[inl_restore_caller_slice_def, DROP_DROP_T, ADD_COMM]) >>
      qexistsl_tac [`callpre`, `lo`] >>
      `lo + n <= i` by gvs[] >>
      `lo + n < LENGTH split.bb_instructions` by decide_tac >>
      `LENGTH callpre.bb_instructions = i + 1` by
        fs[inl_restore_caller_slice_def, LENGTH_TAKE_EQ, MIN_DEF] >>
      `lo + n <= LENGTH callpre.bb_instructions` by decide_tac >> gvs[] >>
      `TAKE n (DROP lo (TAKE i bb.bb_instructions ++ [jump])) =
        TAKE n (DROP lo bb.bb_instructions)` by
        (irule inl_restore_caller_slice_take >> simp[]) >>
      mp_tac (Q.INST [`tb` |-> `callpre:basic_block`,
        `xs` |-> `TAKE i bb.bb_instructions ++ [jump]`, `k` |-> `lo:num`]
         inl_restore_caller_slice_segment) >>
      simp[LENGTH_TAKE_EQ, MIN_DEF] >> decide_tac) >>
  qpat_x_assum `!sb. _ ==> _` (qspec_then `bb` mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`tb`, `lo`] >>
  `LENGTH tb.bb_instructions = LENGTH bb.bb_instructions` by fs[inl_restore_caller_slice_def] >>
  simp[] >> metis_tac[inl_restore_caller_slice_segment]
QED

Theorem inl_restore_splice_caller_slice:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  MEM bb caller.fn_blocks /\ lo + n <= LENGTH bb.bb_instructions /\
  (bb = EL b caller.fn_blocks ==> lo + n <= i \/ i < lo) /\
  EVERY (\inst. inst.inst_opcode <> PHI) (TAKE n (DROP lo bb.bb_instructions)) ==>
  ?tb k. MEM tb out.fn_blocks /\
    k + n <= LENGTH tb.bb_instructions /\
    TAKE n (DROP k tb.bb_instructions) = TAKE n (DROP lo bb.bb_instructions) /\
    tb.bb_label = (if bb = EL b caller.fn_blocks /\ i < lo then
       return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter else bb.bb_label) /\
    (lo = 0 ==> k = 0) /\
    (lo + n = LENGTH bb.bb_instructions ==> k + n = LENGTH tb.bb_instructions)
Proof
  strip_tac >> drule_all inl_restore_splice_cfg >> strip_tac >>
  rename1 `find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (jb,ji)` >>
  `jb = b /\ ji = i` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
  qpat_x_assum `jb = b` SUBST_ALL_TAC >> qpat_x_assum `ji = i` SUBST_ALL_TAC >>
  qabbrev_tac `split = EL b caller.fn_blocks` >>
  mp_tac (Q.INST [`p` |-> `inline_prefix ist.is_inline_count`,
    `ret` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`,
    `n` |-> `ist.is_next_inst_id`, `split` |-> `split:basic_block`] inl_restore_caller_parts) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `out = fix_inline_phis _ _ _ _` kall_tac >>
  `i < LENGTH split.bb_instructions` by decide_tac >>
  drule_all inl_restore_caller_transfer_slice >> simp[]
QED

Theorem inl_restore_caller_multiblock_region:
  inline_cfg_namespace caller callee cut ret p ce /\
  inline_cfg_edges caller callee out cut ret p ce exits /\
  wf_function caller /\ wf_function out /\ fn_entry_label out = fn_entry_label caller /\
  MEM opening caller.fn_blocks /\ MEM closing caller.fn_blocks /\
  EVERY (\bb. MEM bb caller.fn_blocks) mids /\
  inl_restore_cfg_region caller.fn_blocks opening mids closing /\
  cut NOTIN set (MAP (\bb. bb.bb_label) mids) /\
  MEM topening out.fn_blocks /\ MEM tclosing out.fn_blocks /\
  EVERY (\bb. MEM bb out.fn_blocks) tmids /\
  topening.bb_label = (if opening.bb_label = cut then ret else opening.bb_label) /\
  tclosing.bb_label = closing.bb_label /\
  MAP (\bb. bb.bb_label) tmids = MAP (\bb. bb.bb_label) mids ==>
  inl_restore_cfg_region out.fn_blocks topening tmids tclosing
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels caller) /\ ALL_DISTINCT (fn_labels out) /\
    caller.fn_blocks <> [] /\ out.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `(HD out.fn_blocks).bb_label = (HD caller.fn_blocks).bb_label` by
    (Cases_on `out.fn_blocks` >> Cases_on `caller.fn_blocks` >>
     fs[fn_entry_label_def, entry_block_def]) >>
  mp_tac (Q.INST [`fn` |-> `caller:ir_function`] inl_restore_cfg_region_by_label) >>
  impl_tac >- simp[] >>
  disch_then (fn th => qpat_x_assum `inl_restore_cfg_region caller.fn_blocks _ _ _`
    (strip_assume_tac o REWRITE_RULE [th])) >>
  qabbrev_tac `middle_labels = set (MAP (\bb. bb.bb_label) mids)` >>
  qabbrev_tac `targets = closing.bb_label INSERT middle_labels` >>
  `opening.bb_label IN set (fn_labels caller) /\ middle_labels SUBSET set (fn_labels caller) /\
    targets SUBSET set (fn_labels caller)` by
    (fs[Abbr `targets`, Abbr `middle_labels`, SUBSET_DEF, EVERY_MEM, MEM_MAP] >>
     metis_tac[inline_da_block_label]) >>
  `!s d. fn_cfg_edge out s d ==>
      (d IN targets <=> s = (if opening.bb_label = cut then ret else opening.bb_label) \/ s IN middle_labels)` by
    (mp_tac (Q.INST [`opening_label` |-> `opening.bb_label`,
      `middle_set` |-> `middle_labels:string -> bool`, `entry` |-> `ce:string`]
      inl_restore_caller_region_edges) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `topening.bb_label NOTIN targets` by
    (Cases_on `opening.bb_label = cut` >> gvs[inline_cfg_namespace_def, SUBSET_DEF] >> metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `out:ir_function`, `opening` |-> `topening:basic_block`,
    `mids` |-> `tmids:basic_block list`, `closing` |-> `tclosing:basic_block`]
    inl_restore_cfg_region_by_label) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => REWRITE_TAC[th]) >>
  fs[Abbr `targets`] >> metis_tac[]
QED

Theorem inl_restore_window_same_code[local]:
  extend_restore_ok bbs opening a mids closing r /\
  EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) tbs /\
  MEM topening tbs /\ MEM tclosing tbs /\ EVERY (\bb. MEM bb tbs) tmids /\
  ta < LENGTH topening.bb_instructions /\ tr < LENGTH tclosing.bb_instructions /\
  EL ta topening.bb_instructions = EL a opening.bb_instructions /\
  EL tr tclosing.bb_instructions = EL r closing.bb_instructions /\
  inl_restore_interior topening ta tmids tclosing tr =
    inl_restore_interior opening a mids closing r /\
  (if topening = tclosing then tmids = [] /\ ta < tr
   else inl_restore_cfg_region tbs topening tmids tclosing) ==>
  extend_restore_ok tbs topening ta tmids tclosing tr
Proof
  strip_tac >>
  mp_tac (Q.INST [`bbs` |-> `tbs:basic_block list`, `opening` |-> `topening:basic_block`,
    `a` |-> `ta:num`, `mids` |-> `tmids:basic_block list`,
    `closing` |-> `tclosing:basic_block`, `r` |-> `tr:num`] inl_restore_window_cfg) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => REWRITE_TAC[th]) >> asm_rewrite_tac[] >>
  fs[extend_restore_ok_def, inl_restore_interior_def, LET_THM] >> metis_tac[]
QED

Theorem inl_restore_list_window[local]:
  a < r /\ r < LENGTH xs ==>
  TAKE (SUC r - a) (DROP a xs) =
    EL a xs :: (TAKE (r - SUC a) (DROP (SUC a) xs) ++ [EL r xs])
Proof
  strip_tac >>
  `a < LENGTH xs /\ r - SUC a < LENGTH (DROP (SUC a) xs) /\
    SUC r - a = SUC (SUC (r - SUC a)) /\ SUC a + (r - SUC a) = r` by
    (simp[] >> decide_tac) >>
  simp[Once DROP_BY_DROP_SUC, TAKE_def] >>
  simp[Once rich_listTheory.TAKE_SUC_BY_TAKE, EL_DROP, SNOC_APPEND]
QED

Theorem inl_restore_caller_same_block:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  extend_restore_ok caller.fn_blocks bb a [] bb r ==>
  ?tb ta tr. extend_restore_ok out.fn_blocks tb ta [] tb tr /\
    EL ta tb.bb_instructions = EL a bb.bb_instructions /\
    EL tr tb.bb_instructions = EL r bb.bb_instructions /\
    inl_restore_interior tb ta [] tb tr = inl_restore_interior bb a [] bb r
Proof
  strip_tac >>
  drule_all inl_restore_splice_cfg >> strip_tac >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  `MEM bb caller.fn_blocks /\ a < r /\ r < LENGTH bb.bb_instructions /\
     (EL a bb.bb_instructions).inst_opcode = DALLOCA /\
     (EL r bb.bb_instructions).inst_opcode = SETFMP /\
     EVERY (\i. i.inst_opcode <> PHI) (inl_restore_interior bb a [] bb r)` by
    (fs[extend_restore_ok_def, inl_restore_interior_def, LET_THM, EVERY_MEM] >> metis_tac[]) >>
  `i < LENGTH (EL b caller.fn_blocks).bb_instructions` by decide_tac >>
  `bb = EL b caller.fn_blocks ==> (SUC r <= i \/ i < a)` by
    (mp_tac (Q.INST [`split` |-> `EL b caller.fn_blocks`,
      `opening` |-> `bb:basic_block`, `closing` |-> `bb:basic_block`,
      `mids` |-> `[]:basic_block list`, `bbs` |-> `caller.fn_blocks`]
      inl_restore_invoke_outside_window) >> simp[] >> strip_tac >> strip_tac >> gvs[]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (TAKE (SUC r - a) (DROP a bb.bb_instructions))` by
    fs[inl_restore_list_window, EVERY_APPEND, inl_restore_interior_def] >>
  `a + (SUC r - a) <= LENGTH bb.bb_instructions` by decide_tac >>
  qpat_x_assum `out = fix_inline_phis _ _ _ _` kall_tac >>
  mp_tac (Q.INST [`lo` |-> `a:num`, `n` |-> `SUC r - a`]
    inl_restore_splice_caller_slice) >>
  impl_tac >- (simp[] >> decide_tac) >>
  strip_tac >>
  qabbrev_tac `tr = k + (r - a)` >>
  `k < tr /\ tr < LENGTH tb.bb_instructions /\ SUC tr - k = SUC r - a` by
    (simp[Abbr `tr`] >> decide_tac) >>
  `TAKE (SUC tr - k) (DROP k tb.bb_instructions) =
    TAKE (SUC r - a) (DROP a bb.bb_instructions)` by metis_tac[] >>
  qpat_x_assum `TAKE (SUC tr - k) (DROP k _) = _` mp_tac >>
  asm_simp_tac bool_ss[inl_restore_list_window] >>
  simp[inl_restore_interior_def, GSYM SNOC_APPEND] >> strip_tac >>
  `EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) out.fn_blocks` by
    metis_tac[inl_restore_window_block_shape] >>
  qexistsl_tac [`tb`, `k`, `tr`] >>
  `k < LENGTH tb.bb_instructions` by decide_tac >>
  simp[inl_restore_interior_def] >>
  irule inl_restore_window_same_code >> simp[] >>
  qexistsl_tac [`a`, `caller.fn_blocks`, `bb`, `[]`, `bb`, `r`] >>
  simp[inl_restore_interior_def]
QED

Theorem inl_restore_caller_splice_mids[local]:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  ~MEM (EL b caller.fn_blocks) mids /\
  EVERY (\bb. MEM bb caller.fn_blocks /\ EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions) mids ==>
  ?tmids. EVERY (\bb. MEM bb out.fn_blocks) tmids /\
    MAP (\bb. bb.bb_label) tmids = MAP (\bb. bb.bb_label) mids /\
    MAP (\bb. bb.bb_instructions) tmids = MAP (\bb. bb.bb_instructions) mids
Proof
  strip_tac >>
  `!bb. MEM bb mids ==> ?tb. MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
       tb.bb_instructions = bb.bb_instructions` by
    (rpt strip_tac >>
     `bb <> EL b caller.fn_blocks /\ MEM bb caller.fn_blocks /\
        EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by (fs[EVERY_MEM] >> metis_tac[]) >>
     mp_tac (Q.INST [`lo` |-> `0:num`, `n` |-> `LENGTH bb.bb_instructions`]
       inl_restore_splice_caller_slice) >>
     simp[DROP_LENGTH_TOO_LONG] >> strip_tac >>
     qexists_tac `tb` >> gvs[]) >>
  pop_assum (strip_assume_tac o SIMP_RULE bool_ss [GSYM RIGHT_EXISTS_IMP_THM, SKOLEM_THM]) >>
  qexists_tac `MAP f mids` >> simp[EVERY_MAP, EVERY_MEM, MAP_MAP_o, combinTheory.o_DEF] >>
  rpt conj_tac >> irule MAP_CONG >> simp[]
QED

Theorem inl_restore_caller_splice_anchors[local]:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  MEM opening caller.fn_blocks /\ MEM closing caller.fn_blocks /\
  a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
  (opening = EL b caller.fn_blocks ==> i < a) /\
  (closing = EL b caller.fn_blocks ==> r < i) /\
  EVERY (\i. i.inst_opcode <> PHI) (DROP a opening.bb_instructions) /\
  EVERY (\i. i.inst_opcode <> PHI) (TAKE (SUC r) closing.bb_instructions) ==>
  ?topening ta tclosing.
    MEM topening out.fn_blocks /\ MEM tclosing out.fn_blocks /\
    topening.bb_label = (if opening = EL b caller.fn_blocks then
       return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter else opening.bb_label) /\
    tclosing.bb_label = closing.bb_label /\
    ta < LENGTH topening.bb_instructions /\ r < LENGTH tclosing.bb_instructions /\
    EL ta topening.bb_instructions = EL a opening.bb_instructions /\
    EL r tclosing.bb_instructions = EL r closing.bb_instructions /\
    DROP (SUC ta) topening.bb_instructions = DROP (SUC a) opening.bb_instructions /\
    TAKE r tclosing.bb_instructions = TAKE r closing.bb_instructions
Proof
  strip_tac >>
  `TAKE (LENGTH opening.bb_instructions - a) (DROP a opening.bb_instructions) =
    DROP a opening.bb_instructions` by metis_tac[LENGTH_DROP, TAKE_LENGTH_ID_rwt] >>
  mp_tac (Q.INST [`bb` |-> `opening:basic_block`, `lo` |-> `a:num`,
    `n` |-> `LENGTH opening.bb_instructions - a`] inl_restore_splice_caller_slice) >>
  impl_tac >- (simp[] >> decide_tac) >>
  simp[] >> strip_tac >>
  `k < LENGTH tb.bb_instructions /\ LENGTH opening.bb_instructions - a =
    LENGTH tb.bb_instructions - k` by decide_tac >>
  `DROP k tb.bb_instructions = DROP a opening.bb_instructions` by
    metis_tac[LENGTH_DROP, TAKE_LENGTH_ID_rwt] >>
  `EL k tb.bb_instructions = EL a opening.bb_instructions /\
    DROP (SUC k) tb.bb_instructions = DROP (SUC a) opening.bb_instructions` by
    (`DROP k tb.bb_instructions = EL k tb.bb_instructions :: DROP (SUC k) tb.bb_instructions /\
      DROP a opening.bb_instructions = EL a opening.bb_instructions :: DROP (SUC a) opening.bb_instructions` by
       metis_tac[DROP_BY_DROP_SUC] >> metis_tac[CONS_11]) >>
  mp_tac (Q.INST [`bb` |-> `closing:basic_block`, `lo` |-> `0:num`, `n` |-> `SUC r`]
    inl_restore_splice_caller_slice) >>
  impl_tac >- (simp[] >> strip_tac >> fs[]) >>
  simp[] >> strip_tac >>
  rename1 `TAKE (SUC r) tclose.bb_instructions = TAKE (SUC r) closing.bb_instructions` >>
  `r < LENGTH tclose.bb_instructions` by decide_tac >>
  `EL r tclose.bb_instructions = EL r closing.bb_instructions /\
    TAKE r tclose.bb_instructions = TAKE r closing.bb_instructions` by
    (qpat_x_assum `TAKE (SUC r) tclose.bb_instructions = _` mp_tac >>
     simp[rich_listTheory.TAKE_SUC_BY_TAKE, SNOC_11]) >>
  qexistsl_tac [`tb`, `k`, `tclose`] >> Cases_on `opening = EL b caller.fn_blocks` >> fs[]
QED

Theorem inl_restore_splice_caller_window:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  extend_restore_ok caller.fn_blocks opening a mids closing r ==>
  ?topening ta tmids tclosing tr.
    extend_restore_ok out.fn_blocks topening ta tmids tclosing tr /\
    EL ta topening.bb_instructions = EL a opening.bb_instructions /\
    EL tr tclosing.bb_instructions = EL r closing.bb_instructions /\
    inl_restore_interior topening ta tmids tclosing tr =
      inl_restore_interior opening a mids closing r
Proof
  strip_tac >>
  Cases_on `opening = closing`
  >- (`mids = []` by fs[extend_restore_ok_def, LET_THM] >> gvs[] >>
      drule_all inl_restore_caller_same_block >> strip_tac >>
      qexistsl_tac [`tb`, `ta`, `[]`, `tb`, `tr`] >> simp[]) >>
  drule_all inl_restore_splice_cfg >> strip_tac >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  qpat_x_assum `out = fix_inline_phis _ _ _ _` kall_tac >>
  `MEM opening caller.fn_blocks /\ MEM closing caller.fn_blocks /\
    EVERY (\bb. MEM bb caller.fn_blocks) mids /\
    a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
    (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP /\
    EVERY (\i. i.inst_opcode <> PHI) (inl_restore_interior opening a mids closing r)` by
    (fs[extend_restore_ok_def, LET_THM, inl_restore_interior_def, EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\bb. MEM bb caller.fn_blocks /\ EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions) mids /\
    EVERY (\i. i.inst_opcode <> PHI) (DROP a opening.bb_instructions) /\
    EVERY (\i. i.inst_opcode <> PHI) (TAKE (SUC r) closing.bb_instructions)` by
    (qpat_x_assum `EVERY (\i. i.inst_opcode <> PHI) _` mp_tac >>
     simp[inl_restore_interior_def, EVERY_APPEND, EVERY_FLAT, EVERY_MAP,
          rich_listTheory.TAKE_SUC_BY_TAKE, EVERY_SNOC, EVERY_MEM] >>
     strip_tac >>
     `DROP a opening.bb_instructions =
       EL a opening.bb_instructions :: DROP (SUC a) opening.bb_instructions` by
       metis_tac[DROP_BY_DROP_SUC] >> fs[MEM_FLAT, MEM_MAP, EVERY_MEM, PULL_EXISTS] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `i < LENGTH (EL b caller.fn_blocks).bb_instructions` by decide_tac >>
  mp_tac (Q.INST [`split` |-> `EL b caller.fn_blocks`, `bbs` |-> `caller.fn_blocks`]
    inl_restore_invoke_outside_window) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac inl_restore_caller_splice_anchors >> impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  drule_all inl_restore_caller_splice_mids >> strip_tac >>
  `ALL_DISTINCT (fn_labels caller) /\ MEM (EL b caller.fn_blocks) caller.fn_blocks` by
    fs[wf_function_def, oEL_THM, EL_MEM] >>
  `!bb. MEM bb caller.fn_blocks ==>
     (bb.bb_label = (EL b caller.fn_blocks).bb_label <=> bb = EL b caller.fn_blocks)` by
    metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
  `(EL b caller.fn_blocks).bb_label NOTIN set (MAP (\bb. bb.bb_label) mids)` by
    (fs[MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  `topening.bb_label = (if opening.bb_label = (EL b caller.fn_blocks).bb_label then
    return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter else opening.bb_label)` by
    simp[] >>
  `topening <> tclosing` by
    (Cases_on `opening = EL b caller.fn_blocks` >> fs[] >>
     metis_tac[inline_da_block_label, makeSsaCurrentCfgTheory.distinct_labels_same_block]) >>
  `EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
      get_successors (LAST bb.bb_instructions)) caller.fn_blocks` by
    (`o1_fn_shape (reachable_ctx C) caller` by
      (fs[inliner_shape_ok_def, o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
     fs[o1_fn_shape_def, fn_shape_ok_def] >> metis_tac[inl_restore_window_block_shape]) >>
  `inl_restore_cfg_region caller.fn_blocks opening mids closing` by
    (mp_tac (Q.INST [`bbs` |-> `caller.fn_blocks`] inl_restore_window_cfg) >>
     simp[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `inl_restore_cfg_region out.fn_blocks topening tmids tclosing` by
    (mp_tac (Q.INST [`cut` |-> `(EL b caller.fn_blocks).bb_label`,
      `ret` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`,
      `ce` |-> `(HD callee.fn_blocks).bb_label`,
      `exits` |-> `\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb`,
      `p` |-> `inline_prefix ist.is_inline_count`] inl_restore_caller_multiblock_region) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) out.fn_blocks` by
    metis_tac[inl_restore_window_block_shape] >>
  qexistsl_tac [`topening`, `ta`, `tmids`, `tclosing`, `r`] >>
  simp[inl_restore_interior_def] >>
  mp_tac (Q.INST [`bbs` |-> `caller.fn_blocks`, `tbs` |-> `out.fn_blocks`, `tr` |-> `r:num`]
    inl_restore_window_same_code) >>
  simp[inl_restore_interior_def]
QED

Theorem inl_restore_rewrite_use_origin[local]:
  MEM j (FST (rewrite_inline_inst args outs ret (clone_instruction p labs i) k)) /\
  MEM (Var u) j.inst_operands ==>
  MEM (Var u) args \/ (?x. u = STRCAT p x /\ MEM (Var x) i.inst_operands)
Proof
  Cases_on `is_param_opcode i.inst_opcode`
  >- (Cases_on `k < LENGTH args` >>
      simp[rewrite_inline_inst_def, clone_instruction_def, inline_da_clone_operand_var] >>
      strip_tac >> gvs[inline_da_clone_operand_var] >> metis_tac[EL_MEM]) >>
  Cases_on `i.inst_opcode = RET \/ i.inst_opcode = RETFMP`
  >- (simp[rewrite_inline_inst_def, clone_instruction_def, MEM_APPEND, indexedListsTheory.MEM_MAPi] >>
      strip_tac >> gvs[] >>
      `MEM (Var u) (MAP (clone_operand p labs) i.inst_operands)` by
        (dxrule_then assume_tac EL_MEM >> fs[MEM_FILTER] >>
         metis_tac[rich_listTheory.MEM_TAKE]) >>
      gvs[inline_da_clone_operand_var]) >>
  simp[rewrite_inline_inst_def, clone_instruction_def, inline_da_clone_operand_var] >> strip_tac >> gvs[inline_da_clone_operand_var]
QED

Theorem inl_restore_raw_use_origin[local]:
  MEM i (fn_insts (SND (inline_call_site p ret n caller callee b k))) /\
  MEM (Var u) i.inst_operands ==>
  MEM i (fn_insts caller) \/
  MEM (Var u) (rotate_invoke_ops (EL k (EL b caller.fn_blocks).bb_instructions).inst_operands) \/
  (?x src. u = STRCAT p x /\ MEM src (fn_insts callee) /\ MEM (Var x) src.inst_operands)
Proof
  strip_tac >> drule inline_call_site_fields_origin >> strip_tac >> gvs[oEL_THM] >>
  qabbrev_tac `args = rotate_invoke_ops (EL k (EL b caller.fn_blocks).bb_instructions).inst_operands` >>
  qabbrev_tac `outs = (EL k (EL b caller.fn_blocks).bb_instructions).inst_outputs` >>
  `?ci idx. MEM ci (fn_insts (clone_function p callee)) /\
       MEM ri (FST (rewrite_inline_inst args outs ret ci idx))` by
    (fs[MEM_fn_insts_blocks_iff, unitLabelMapIdentityTheory.fn_insts_MEM] >>
     metis_tac[rewrite_inline_blocks_mem]) >>
  drule clone_function_inst_origin >> strip_tac >>
  fs[inline_inst_fields_def] >>
  metis_tac[inl_restore_rewrite_use_origin]
QED

Theorem inl_restore_splice_use_origin:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,k) /\
  MEM i (fn_insts out) /\ MEM (Var u) i.inst_operands ==>
  MEM i (fn_insts caller) \/
  (i.inst_opcode = PHI /\ ?src. MEM src (fn_insts caller) /\ src.inst_opcode = PHI /\
      MEM (Var u) src.inst_operands) \/
  MEM (Var u) (rotate_invoke_ops (EL k (EL b caller.fn_blocks).bb_instructions).inst_operands) \/
  (?x src. u = STRCAT (inline_prefix ist.is_inline_count) x /\
     MEM src (fn_insts callee) /\ MEM (Var x) src.inst_operands)
Proof
  strip_tac >> drule inline_one_site_cases >> strip_tac >> gvs[]
  >- (rename1 `find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (block_index,call_index)` >>
      mp_tac (Q.INST [`b` |-> `block_index:num`, `k` |-> `call_index:num`,
        `p` |-> `inline_prefix ist.is_inline_count`, `n` |-> `ist.is_next_inst_id`,
        `ret` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`]
        inl_restore_raw_use_origin) >> simp[] >> metis_tac[]) >>
  rename1 `find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (block_index,call_index)` >>
  `!j. MEM j (fn_insts raw) /\ MEM (Var u) j.inst_operands ==>
    MEM j (fn_insts caller) \/
    MEM (Var u) (rotate_invoke_ops (EL call_index (EL block_index caller.fn_blocks).bb_instructions).inst_operands) \/
    (?x src. u = STRCAT (inline_prefix ist.is_inline_count) x /\
       MEM src (fn_insts callee) /\ MEM (Var x) src.inst_operands)` by
    (gen_tac >>
     mp_tac (Q.INST [`b` |-> `block_index:num`, `k` |-> `call_index:num`,
       `p` |-> `inline_prefix ist.is_inline_count`, `n` |-> `ist.is_next_inst_id`,
       `ret` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`,
       `i` |-> `j:instruction`] inl_restore_raw_use_origin) >> simp[]) >>
  Cases_on `i.inst_opcode = PHI`
  >- (qpat_x_assum `MEM i (fn_insts _)` mp_tac >>
      pure_rewrite_tac [unitLabelMapIdentityTheory.fn_insts_MEM] >> strip_tac >>
      drule_all inline_cfg_fix_phi_origin >> strip_tac >>
      `MEM src (fn_insts raw)` by
        (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
      `MEM (Var u) src.inst_operands` by
        (qpat_x_assum `i = _` (fn th => fs[th, COND_RAND, cfgTransformTheory.subst_label_inst_def,
          AllCaseEqs(), MEM_MAP]) >>
         rename1 `MEM rbb raw.fn_blocks` >>
         Cases_on `MEM rbb.bb_label (bb_succs rb)` >> gvs[] >>
         rename1 `Var u = cfgTransform$subst_label_op _ _ op` >>
         Cases_on `op` >> gvs[cfgTransformTheory.subst_label_op_def, AllCaseEqs()]) >>
      pure_rewrite_tac [GSYM unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
  drule_all fix_inline_phis_nonphi_origin >> strip_tac >> metis_tac[]
QED

Theorem inl_restore_splice_caller_confined:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,k) /\
  inliner_site_fresh C ist /\ MEM caller (reachable_ctx C).ctx_functions /\
  extend_restore_ok caller.fn_blocks opening a mids closing r /\
  inl_restore_confined caller opening a mids closing r /\
  EL ta topening.bb_instructions = EL a opening.bb_instructions /\
  EL tr tclosing.bb_instructions = EL r closing.bb_instructions /\
  inl_restore_interior topening ta tmids tclosing tr =
    inl_restore_interior opening a mids closing r ==>
  inl_restore_confined out topening ta tmids tclosing tr
Proof
  strip_tac >>
  qpat_assum `inl_restore_confined caller _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_restore_confined_def]) >>
  drule_all inl_restore_splice_caller_derived >> strip_tac >>
  `MEM v (cfgTransform$fn_all_vars caller)` by
    (fs[extend_restore_ok_def, LET_THM] >>
     metis_tac[cfgTransformProofsTheory.inst_output_in_fn_all_vars, EL_MEM, MEM]) >>
  `!u x. u IN pointer_derived_vars caller {v} ==>
     u <> STRCAT (inline_prefix ist.is_inline_count) x` by
    (drule inl_restore_derived_in_fn_all_vars >>
     simp[SUBSET_DEF] >>
     metis_tac[functionInlinerSiteFitFreshVarsTheory.inl_fit_reachable_var_fresh]) >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  qabbrev_tac `call = EL k (EL b caller.fn_blocks).bb_instructions` >>
  `MEM call (fn_insts caller)` by
    (simp[Abbr `call`, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `!u. MEM (Var u) (rotate_invoke_ops call.inst_operands) ==>
     u NOTIN pointer_derived_vars caller {v}` by
    (rpt strip_tac >>
     `MEM (Var u) call.inst_operands` by
       (Cases_on `call.inst_operands` >> fs[rotate_invoke_ops_def, MEM_APPEND]) >>
     metis_tac[inl_restore_call_use_excluded, MEM]) >>
  `!j. j.inst_opcode = PHI ==>
     j <> EL r closing.bb_instructions /\ ~MEM j (inl_restore_interior opening a mids closing r)` by
    (fs[extend_restore_ok_def, LET_THM, inl_restore_interior_def, EVERY_MEM] >>
     rpt strip_tac >> gvs[] >> metis_tac[]) >>
  simp[inl_restore_confined_def] >>
  rpt strip_tac >>
  `w IN pointer_derived_vars caller {v}` by fs[SUBSET_DEF] >>
  drule_all inl_restore_splice_use_origin >> strip_tac >>
  fs[GSYM markerTheory.Abbrev_def] >> metis_tac[]
QED

Theorem inl_restore_rewrite_reads[local]:
  !xs k.
    ~MEM (Var v) args /\
    EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
      ~MEM (Var v) i.inst_operands) xs ==>
    FILTER (\i. MEM (Var v) i.inst_operands) (FST (rewrite_inline_insts args outs ret xs k)) =
    FILTER (\i. MEM (Var v) i.inst_operands) xs
Proof
  Induct >> simp[rewrite_inline_insts_def, pairTheory.UNCURRY, FILTER_APPEND_DISTRIB] >>
  rpt strip_tac >>
  `FILTER (\i. MEM (Var v) i.inst_operands) (FST (rewrite_inline_inst args outs ret h k)) =
    FILTER (\i. MEM (Var v) i.inst_operands) [h]` suffices_by
    (Cases_on `MEM (Var v) h.inst_operands` >> simp[] >> metis_tac[]) >>
  Cases_on `is_param_opcode h.inst_opcode`
  >- (Cases_on `k < LENGTH args` >> gvs[rewrite_inline_inst_def] >> metis_tac[EL_MEM]) >>
  Cases_on `h.inst_opcode = RET \/ h.inst_opcode = RETFMP` >> gvs[rewrite_inline_inst_def] >>
  simp[FILTER_APPEND_DISTRIB, FILTER_EQ_NIL, EVERY_MEM, indexedListsTheory.MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >>
  drule EL_MEM >> simp[MEM_FILTER] >>
  metis_tac[rich_listTheory.MEM_TAKE]
QED

Theorem inl_restore_rewrite_block_reads[local]:
  !bbs k. ~MEM (Var v) args /\
    EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
      ~MEM (Var v) i.inst_operands) (fn_insts_blocks bbs) ==>
    FILTER (\i. MEM (Var v) i.inst_operands)
        (fn_insts_blocks (FST (rewrite_inline_blocks args outs ret bbs k))) =
    FILTER (\i. MEM (Var v) i.inst_operands) (fn_insts_blocks bbs)
Proof
  Induct >> simp[rewrite_inline_blocks_def, fn_insts_blocks_def, pairTheory.UNCURRY] >>
  simp[rewrite_inline_block_def, pairTheory.UNCURRY, EVERY_APPEND, FILTER_APPEND_DISTRIB] >>
  metis_tac[inl_restore_rewrite_reads]
QED

Theorem inl_restore_reads_count_fields[local]:
  LENGTH (FILTER (\x. MEM (Var v) (FST (SND x))) (MAP inline_ptr_fields xs)) =
  LENGTH (FILTER (\i. MEM (Var v) i.inst_operands) xs)
Proof
  Induct_on `xs` >> simp[inline_ptr_fields_def] >>
  Cases_on `h.inst_opcode = PHI` >> simp[MEM_FILTER, COND_RAND]
QED

Theorem inl_restore_reads_count_renumber[local]:
  LENGTH (FILTER (\i. MEM (Var v) i.inst_operands)
    (fn_insts_blocks (SND (renumber_inline_blocks n bbs)))) =
  LENGTH (FILTER (\i. MEM (Var v) i.inst_operands) (fn_insts_blocks bbs))
Proof
  pure_rewrite_tac[GSYM inl_restore_reads_count_fields] >>
  `MAP inline_ptr_fields (fn_insts_blocks (SND (renumber_inline_blocks n bbs))) =
    MAP inline_ptr_fields (fn_insts_blocks bbs)` by
    (irule inline_renumber_inst_projection >> simp[inline_ptr_fields_def]) >>
  simp[]
QED

Theorem inl_restore_reads_count_fix_phis[local]:
  LENGTH (FILTER (\i. MEM (Var v) i.inst_operands) (fn_insts (fix_inline_phis old ret rb raw))) =
  LENGTH (FILTER (\i. MEM (Var v) i.inst_operands) (fn_insts raw))
Proof
  SIMP_TAC bool_ss[GSYM inl_restore_reads_count_fields, inline_ptr_fields_fix_phis]
QED

Theorem inl_restore_reads_count_clone[local]:
  LENGTH (FILTER (\i. MEM (Var (STRCAT p v)) i.inst_operands) (fn_insts (clone_function p fn))) =
  LENGTH (FILTER (\i. MEM (Var v) i.inst_operands) (fn_insts fn))
Proof
  simp[fn_insts_def, clone_function_def] >>
  Q.SPEC_TAC (`fn.fn_blocks`,`bbs`) >> Induct >>
  simp[fn_insts_blocks_def, clone_basic_block_def, FILTER_APPEND_DISTRIB,
       FILTER_MAP, combinTheory.o_DEF, clone_instruction_def,
       inline_da_clone_operand_var, stringTheory.STRCAT_11]
QED

Theorem inl_restore_raw_reads_count[local]:
  b < LENGTH caller.fn_blocks /\ k < LENGTH (EL b caller.fn_blocks).bb_instructions /\
  ~EXISTS (\i. MEM (Var (STRCAT p v)) i.inst_operands) (fn_insts caller) /\
  EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
     ~MEM (Var v) i.inst_operands) (fn_insts callee) ==>
  LENGTH (FILTER (\i. MEM (Var (STRCAT p v)) i.inst_operands)
    (fn_insts (SND (inline_call_site p ret n caller callee b k)))) =
  LENGTH (FILTER (\i. MEM (Var v) i.inst_operands) (fn_insts callee))
Proof
  strip_tac >>
  qabbrev_tac `bb = EL b caller.fn_blocks` >>
  qabbrev_tac `w = STRCAT p v` >>
  qabbrev_tac `args = rotate_invoke_ops (EL k bb.bb_instructions).inst_operands` >>
  qabbrev_tac `prefix = LUPDATE (bb with bb_instructions := TAKE k bb.bb_instructions ++
      [<|inst_id := n; inst_opcode := JMP;
         inst_operands := [Label (case (clone_function p callee).fn_blocks of
           [] => "" | eb::_ => eb.bb_label)]; inst_outputs := []|>])
      b caller.fn_blocks` >>
  qabbrev_tac `suffix = <|bb_label := ret; bb_instructions := DROP (SUC k) bb.bb_instructions|>` >>
  `oEL b caller.fn_blocks = SOME bb /\ MEM bb caller.fn_blocks` by
    simp[Abbr `bb`, oEL_THM, EL_MEM] >>
  `!i. MEM i (fn_insts caller) ==> ~MEM (Var w) i.inst_operands` by fs[EXISTS_MEM, EVERY_MEM, combinTheory.o_DEF] >>
  `~MEM (Var w) args` by
    (`MEM (EL k bb.bb_instructions) (fn_insts caller)` by
       (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
     first_x_assum drule >>
     simp[Abbr `args`] >>
     Cases_on `(EL k bb.bb_instructions).inst_operands` >>
     simp[rotate_invoke_ops_def, MEM_APPEND]) >>
  `FILTER (\i. MEM (Var w) i.inst_operands) (fn_insts_blocks prefix) = []` by
    (simp[Abbr `prefix`, FILTER_EQ_NIL, EVERY_MEM, MEM_fn_insts_blocks_iff] >>
     rpt strip_tac >> fs[MEM_APPEND] >>
     drule MEM_LUPDATE_E >> strip_tac >> gvs[] >>
     fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[MEM_TAKE]) >>
  `FILTER (\i. MEM (Var w) i.inst_operands) suffix.bb_instructions = []` by
    (fs[Abbr `suffix`, FILTER_EQ_NIL, EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[MEM_DROP_IMP]) >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`ret`, `p`, `n`, `k`, `callee`] assume_tac) >>
  FULL_SIMP_TAC bool_ss [GSYM markerTheory.Abbrev_def] >>
  `EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
    ~MEM (Var w) i.inst_operands) (fn_insts (clone_function p callee))` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     drule clone_function_inst_origin >> strip_tac >>
     fs[Abbr `w`, inline_inst_fields_def, clone_instruction_def, inline_da_clone_operand_var,
        stringTheory.STRCAT_11] >> metis_tac[]) >>
  `!xs ys. fn_insts_blocks (xs ++ ys) = fn_insts_blocks xs ++ fn_insts_blocks ys` by
    simp[venomFnInstsProofsTheory.fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND] >>
  FULL_SIMP_TAC bool_ss [fn_insts_def] >>
  simp[fn_insts_blocks_def, FILTER_APPEND_DISTRIB,
       inl_restore_reads_count_renumber, inl_restore_rewrite_block_reads] >>
  PURE_REWRITE_TAC [GSYM fn_insts_def] >>
  simp[Abbr `w`, inl_restore_reads_count_clone]
QED

Theorem inl_restore_splice_reads_count[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,k) /\
  inliner_site_fresh C ist /\ MEM caller (reachable_ctx C).ctx_functions /\
  EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
     ~MEM (Var v) i.inst_operands) (fn_insts callee) ==>
  LENGTH (FILTER (\i. MEM (Var (STRCAT (inline_prefix ist.is_inline_count) v)) i.inst_operands) (fn_insts out)) =
  LENGTH (FILTER (\i. MEM (Var v) i.inst_operands) (fn_insts callee))
Proof
  strip_tac >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  `~EXISTS (\i. MEM (Var (STRCAT (inline_prefix ist.is_inline_count) v)) i.inst_operands) (fn_insts caller)` by
    (fs[EXISTS_MEM, EVERY_MEM, combinTheory.o_DEF] >>
     rpt strip_tac >>
     `MEM (STRCAT (inline_prefix ist.is_inline_count) v) (cfgTransform$fn_all_vars caller)` by
       (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
        metis_tac[cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars]) >>
     metis_tac[functionInlinerSiteFitFreshVarsTheory.inl_fit_reachable_var_fresh]) >>
  drule inline_one_site_cases >> strip_tac >> gvs[] >>
  simp[inl_restore_reads_count_fix_phis] >>
  rename1 `find_invoke_site _ _ _ _ = SOME (block_index,call_index)` >>
  mp_tac (Q.INST [`b` |-> `block_index:num`, `k` |-> `call_index:num`,
    `p` |-> `inline_prefix ist.is_inline_count`, `n` |-> `ist.is_next_inst_id`,
    `ret` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`]
    inl_restore_raw_reads_count) >> simp[]
QED

Theorem inl_restore_nub_window:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  inl_restore_confined fn opening a mids closing r ==>
  extend_restore_ok fn.fn_blocks opening a (nub mids) closing r /\
  inl_restore_confined fn opening a (nub mids) closing r
Proof
  `!i. MEM i (inl_restore_interior opening a (nub mids) closing r) <=>
        MEM i (inl_restore_interior opening a mids closing r)` by
     (Cases_on `opening = closing` >>
      simp[inl_restore_interior_def, MEM_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS, MEM_nub]) >>
  fs[extend_restore_ok_def, LET_THM, GSYM inl_restore_interior_def,
     inl_restore_confined_def, EVERY_MEM, MEM_nub] >>
  Cases_on `opening = closing` >> gvs[MEM_MAP, PULL_EXISTS, MEM_nub] >>
  rpt strip_tac >> res_tac >> metis_tac[]
QED

Theorem inl_restore_window_members[local]:
  extend_restore_ok fn.fn_blocks opening a mids closing r ==>
  set (EL r closing.bb_instructions :: inl_restore_interior opening a mids closing r)
    SUBSET set (fn_insts fn)
Proof
  strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
    EVERY (\bb. MEM bb fn.fn_blocks) mids /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  qpat_x_assum `extend_restore_ok _ _ _ _ _ _` kall_tac >>
  Cases_on `opening = closing` >>
  fs[inl_restore_interior_def, SUBSET_DEF, fn_insts_def, MEM_fn_insts_blocks_iff,
     EVERY_MEM, MEM_APPEND, MEM_FLAT, MEM_MAP, FORALL_AND_THM, DISJ_IMP_THM, PULL_EXISTS] >>
  metis_tac[EL_MEM, MEM_TAKE, MEM_DROP_IMP]
QED

Theorem inl_restore_distinct_flat_parts[local]:
  !xs. ALL_DISTINCT (FLAT xs) ==> EVERY ALL_DISTINCT xs
Proof
  Induct >> simp[ALL_DISTINCT_APPEND]
QED

Theorem inl_restore_source_blocks_distinct[local]:
  wf_function fn /\ EVERY (\bb. MEM bb fn.fn_blocks) bbs /\ ALL_DISTINCT bbs ==>
  ALL_DISTINCT (fn_insts_blocks bbs)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_insts fn)` by
    metis_tac[wf_function_def, venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct,
      ALL_DISTINCT_MAP] >>
  fs[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat] >>
  `!bb. MEM bb fn.fn_blocks ==> ALL_DISTINCT bb.bb_instructions` by
    (drule inl_restore_distinct_flat_parts >> simp[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF]) >>
  irule o1PartialScheduleTheory.ALL_DISTINCT_FLAT_EL_apart >>
  conj_tac
  >~ [`EVERY ALL_DISTINCT _`]
  >- (fs[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >> metis_tac[]) >>
  simp[LENGTH_MAP] >> rpt strip_tac >> fs[EL_MAP, EVERY_MEM] >>
  `EL i bbs <> EL j bbs` by metis_tac[ALL_DISTINCT_EL_IMP] >>
  `MEM (EL i bbs) fn.fn_blocks /\ MEM (EL j bbs) fn.fn_blocks` by simp[EL_MEM] >>
  qpat_x_assum `MEM (EL i bbs) fn.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum `MEM (EL j bbs) fn.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  metis_tac[o1PartialScheduleTheory.ALL_DISTINCT_FLAT_EL_disjoint, EL_MAP, LENGTH_MAP]
QED

Theorem inl_restore_distinct_restore_prefix[local]:
  ALL_DISTINCT xs /\ r < LENGTH xs /\ n + k <= r ==>
  ALL_DISTINCT (EL r xs :: TAKE n (DROP k xs))
Proof
  simp[ALL_DISTINCT_TAKE, ALL_DISTINCT_DROP] >>
  rpt strip_tac >> fs[MEM_EL] >>
  rename1 `idx < LENGTH (TAKE n (DROP k xs))` >>
  `n <= LENGTH (DROP k xs)` by simp[] >>
  fs[LENGTH_TAKE] >>
  `idx + k < LENGTH xs /\ idx + k <> r` by decide_tac >>
  metis_tac[EL_TAKE, EL_DROP, ALL_DISTINCT_EL_IMP]
QED

Theorem inl_restore_window_distinct[local]:
  wf_function fn /\ ALL_DISTINCT mids /\
  extend_restore_ok fn.fn_blocks opening a mids closing r ==>
  ALL_DISTINCT
    (EL r closing.bb_instructions :: inl_restore_interior opening a mids closing r)
Proof
  strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
    EVERY (\bb. MEM bb fn.fn_blocks) mids /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  Cases_on `opening = closing`
  >- (gvs[inl_restore_interior_def] >>
      `a < r` by fs[extend_restore_ok_def, LET_THM] >>
      `ALL_DISTINCT closing.bb_instructions` by
        (mp_tac (Q.INST [`bbs` |-> `[closing:basic_block]`] inl_restore_source_blocks_distinct) >>
         simp[fn_insts_blocks_def]) >>
      mp_tac (Q.INST [`n` |-> `r - SUC a`, `k` |-> `SUC a`, `xs` |-> `closing.bb_instructions`]
        (INST_TYPE [alpha |-> Type `:instruction`] inl_restore_distinct_restore_prefix)) >> simp[]) >>
  `~MEM opening mids /\ ~MEM closing mids` by
    (fs[extend_restore_ok_def, LET_THM, MEM_MAP, EVERY_MEM, MEM_APPEND, MEM_FLAT, PULL_EXISTS] >>
     metis_tac[EL_MEM]) >>
  `ALL_DISTINCT (fn_insts_blocks (closing::opening::mids))` by
    (irule inl_restore_source_blocks_distinct >> simp[] >> metis_tac[]) >>
  fs[fn_insts_blocks_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, ALL_DISTINCT_APPEND] >>
  `~MEM (EL r closing.bb_instructions) (TAKE r closing.bb_instructions)` by
    (mp_tac (Q.INST [`n` |-> `r:num`, `k` |-> `0`, `xs` |-> `closing.bb_instructions`]
      (INST_TYPE [alpha |-> Type `:instruction`] inl_restore_distinct_restore_prefix)) >> simp[]) >>
  simp[inl_restore_interior_def, ALL_DISTINCT_APPEND, ALL_DISTINCT_TAKE, ALL_DISTINCT_DROP] >>
  qpat_x_assum `extend_restore_ok _ _ _ _ _ _` kall_tac >>
  rpt conj_tac >> rpt strip_tac >>
  fs[] >> metis_tac[EL_MEM, MEM_TAKE, MEM_DROP_IMP]
QED

Theorem inl_restore_window_read_count[local]:
  MAP inline_inst_fields ys = MAP inline_inst_fields (MAP (clone_instruction p labs) xs) ==>
  LENGTH (FILTER (\i. MEM (Var (STRCAT p v)) i.inst_operands) ys) =
  LENGTH (FILTER (\i. MEM (Var v) i.inst_operands) xs)
Proof
  qid_spec_tac `ys` >> Induct_on `xs` >> Cases_on `ys` >>
  simp[inline_inst_fields_def, clone_instruction_def, inline_da_clone_operand_var,
       stringTheory.STRCAT_11, COND_RAND]
QED

Theorem inl_restore_equal_read_count[local]:
  ALL_DISTINCT xs /\ ALL_DISTINCT ys /\ ALL_DISTINCT actual /\ ALL_DISTINCT window /\
  set (FILTER f xs) = set (FILTER f ys) /\
  set window SUBSET set actual /\
  LENGTH (FILTER f xs) = LENGTH (FILTER g actual) /\
  LENGTH (FILTER f ys) = LENGTH (FILTER g window) ==>
  set (FILTER g actual) = set (FILTER g window)
Proof
  strip_tac >>
  `CARD (set (FILTER f xs)) = LENGTH (FILTER f xs) /\
   CARD (set (FILTER f ys)) = LENGTH (FILTER f ys) /\
   CARD (set (FILTER g actual)) = LENGTH (FILTER g actual) /\
   CARD (set (FILTER g window)) = LENGTH (FILTER g window)` by
    simp[ALL_DISTINCT_CARD_LIST_TO_SET, FILTER_ALL_DISTINCT] >>
  CONV_TAC SYM_CONV >>
  irule cardinalityCoreTheory.CARD_SUBSET_EQ >>
  fs[SUBSET_DEF, MEM_FILTER] >> metis_tac[]
QED

Theorem inl_restore_splice_callee_confined:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,k) /\
  extend_restore_ok callee.fn_blocks opening a mids closing r /\
  inl_restore_confined callee opening a mids closing r /\
  ALL_DISTINCT mids /\
  extend_restore_ok out.fn_blocks topening ta tmids tclosing tr /\
  ALL_DISTINCT tmids /\
  inline_inst_fields (EL ta topening.bb_instructions) =
    inline_inst_fields (clone_instruction (inline_prefix ist.is_inline_count)
      (fn_labels callee) (EL a opening.bb_instructions)) /\
  inline_inst_fields (EL tr tclosing.bb_instructions) =
    inline_inst_fields (clone_instruction (inline_prefix ist.is_inline_count)
      (fn_labels callee) (EL r closing.bb_instructions)) /\
  MAP inline_inst_fields (inl_restore_interior topening ta tmids tclosing tr) =
    MAP inline_inst_fields (MAP (clone_instruction (inline_prefix ist.is_inline_count) (fn_labels callee))
      (inl_restore_interior opening a mids closing r)) ==>
  inl_restore_confined out topening ta tmids tclosing tr
Proof
  strip_tac >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  `o1_fn_shape (reachable_ctx C) callee /\ param_layout_ok callee` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
  `wf_function callee` by fs[o1_fn_shape_def, fn_shape_ok_def] >>
  `ALL_DISTINCT (fn_insts callee) /\ ALL_DISTINCT (fn_insts out)` by
    metis_tac[wf_function_def, venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct, ALL_DISTINCT_MAP] >>
  qpat_assum `inl_restore_confined callee _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_restore_confined_def]) >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  `pointer_derived_vars out {STRCAT p v} SUBSET IMAGE (STRCAT p) (pointer_derived_vars callee {v})` by
    (simp[Abbr `p`] >> drule_all inl_restore_splice_callee_derived >> simp[]) >>
  `MAP inline_inst_fields
       (EL tr tclosing.bb_instructions :: inl_restore_interior topening ta tmids tclosing tr) =
     MAP inline_inst_fields (MAP (clone_instruction p (fn_labels callee))
       (EL r closing.bb_instructions :: inl_restore_interior opening a mids closing r))` by simp[] >>
  drule_all inl_restore_window_interior_ordinary >> strip_tac >>
  `(EL r closing.bb_instructions).inst_opcode = SETFMP` by
    fs[extend_restore_ok_def, LET_THM] >>
  `!i. MEM i (fn_insts callee) /\ (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
    !x. x IN pointer_derived_vars callee {v} ==> ~MEM (Var x) i.inst_operands` by
    (rpt strip_tac >>
     `i <> EL r closing.bb_instructions` by
       (CCONTR_TAC >> gvs[is_param_opcode_def]) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (EL r closing.bb_instructions :: inl_restore_interior opening a mids closing r) /\
   ALL_DISTINCT (EL tr tclosing.bb_instructions :: inl_restore_interior topening ta tmids tclosing tr)` by
    metis_tac[inl_restore_window_distinct] >>
  `set (EL r closing.bb_instructions :: inl_restore_interior opening a mids closing r)
       SUBSET set (fn_insts callee)` by metis_tac[inl_restore_window_members] >>
  `set (EL tr tclosing.bb_instructions :: inl_restore_interior topening ta tmids tclosing tr)
       SUBSET set (fn_insts out)` by metis_tac[inl_restore_window_members] >>
  `!x. x IN pointer_derived_vars callee {v} ==>
      set (FILTER (\i. MEM (Var x) i.inst_operands) (fn_insts callee)) =
      set (FILTER (\i. MEM (Var x) i.inst_operands)
        (EL r closing.bb_instructions :: inl_restore_interior opening a mids closing r))` by
    (fs[EXTENSION, MEM_FILTER, SUBSET_DEF] >> metis_tac[]) >>
  `!x. x IN pointer_derived_vars callee {v} ==>
      LENGTH (FILTER (\i. MEM (Var (STRCAT p x)) i.inst_operands) (fn_insts out)) =
      LENGTH (FILTER (\i. MEM (Var x) i.inst_operands) (fn_insts callee))` by
    (simp[Abbr `p`] >> rpt strip_tac >>
     irule inl_restore_splice_reads_count >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  `!x. x IN pointer_derived_vars callee {v} ==>
      set (FILTER (\i. MEM (Var (STRCAT p x)) i.inst_operands) (fn_insts out)) =
      set (FILTER (\i. MEM (Var (STRCAT p x)) i.inst_operands)
        (EL tr tclosing.bb_instructions :: inl_restore_interior topening ta tmids tclosing tr))` by
    (rpt strip_tac >> irule (INST_TYPE [alpha |-> Type `:instruction`] inl_restore_equal_read_count) >> simp[] >>
     qexistsl_tac [`(\i. MEM (Var x) i.inst_operands)`,
       `fn_insts callee`, `EL r closing.bb_instructions :: inl_restore_interior opening a mids closing r`] >>
     mp_tac (Q.INST [`v` |-> `x:string`, `labs` |-> `fn_labels callee`,
       `xs` |-> `EL r closing.bb_instructions :: inl_restore_interior opening a mids closing r`,
       `ys` |-> `EL tr tclosing.bb_instructions :: inl_restore_interior topening ta tmids tclosing tr`]
       inl_restore_window_read_count) >> simp[]) >>
  `(EL ta topening.bb_instructions).inst_outputs = [STRCAT p v]` by
    fs[inline_inst_fields_def, clone_instruction_def] >>
  fs[inl_restore_confined_def, EXTENSION, MEM_FILTER, SUBSET_DEF, IN_IMAGE] >>
  metis_tac[]
QED

Theorem inl_restore_unique_confined_restore[local]:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  inl_restore_confined fn opening a mids closing r /\
  MEM i (fn_insts fn) /\ i.inst_opcode = SETFMP /\
  i.inst_operands = (EL r closing.bb_instructions).inst_operands ==>
  i = EL r closing.bb_instructions
Proof
  strip_tac >>
  `?v. (EL a opening.bb_instructions).inst_outputs = [v] /\
    (EL r closing.bb_instructions).inst_operands = [Var v] /\
    EVERY (\j. j.inst_opcode <> SETFMP) (inl_restore_interior opening a mids closing r)` by
    (fs[extend_restore_ok_def, LET_THM, inl_restore_interior_def, EVERY_MEM] >> metis_tac[]) >>
  `v IN pointer_derived_vars fn {v}` by simp[roots_in_pointer_derived_vars] >>
  fs[inl_restore_confined_def, EVERY_MEM] >> metis_tac[MEM]
QED

Theorem inl_restore_instruction_position[local]:
  MEM inst (fn_insts fn) ==>
  ?bb k. MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
    EL k bb.bb_instructions = inst
Proof
  simp[unitLabelMapIdentityTheory.fn_insts_MEM, MEM_EL, PULL_EXISTS] >>
  metis_tac[]
QED

Theorem inl_restore_splice_window_confined:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inl_restore_discipline caller /\ inl_restore_discipline callee /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  !closing r. MEM closing out.fn_blocks /\ r < LENGTH closing.bb_instructions /\
      (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids. extend_restore_ok out.fn_blocks opening a mids closing r /\
      inl_restore_confined out opening a mids closing r
Proof
  strip_tac >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  `?b i. find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i)` by
    (drule inline_one_site_cases >> metis_tac[]) >>
  rpt strip_tac >>
  qabbrev_tac `inst = EL r closing.bb_instructions` >>
  `MEM inst (fn_insts out)` by
    (simp[Abbr `inst`, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  drule_all inl_restore_splice_setfmp_origin >> strip_tac
  >- ( `?sc sr. MEM sc caller.fn_blocks /\ sr < LENGTH sc.bb_instructions /\
         EL sr sc.bb_instructions = inst` by
         metis_tac[inl_restore_instruction_position] >>
       qpat_x_assum `inl_restore_discipline caller` (strip_assume_tac o REWRITE_RULE [inl_restore_discipline_def]) >>
       `?so sa sm v. extend_restore_ok caller.fn_blocks so sa sm sc sr /\
        inl_restore_confined caller so sa sm sc sr /\ (EL sa so.bb_instructions).inst_outputs = [v] /\
        inl_restore_redefined_before_use caller sc sr (pointer_derived_vars caller {v})` by metis_tac[] >>
       drule_all inl_restore_splice_caller_window >> strip_tac >>
       drule_all inl_restore_splice_caller_confined >> strip_tac >>
       `MEM tclosing out.fn_blocks /\ tr < LENGTH tclosing.bb_instructions` by
         fs[extend_restore_ok_def, LET_THM] >>
       `tclosing = closing /\ tr = r` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
       metis_tac[]) >>
  `?sc sr. MEM sc callee.fn_blocks /\ sr < LENGTH sc.bb_instructions /\
      EL sr sc.bb_instructions = src` by
    metis_tac[inl_restore_instruction_position] >>
  qpat_x_assum `inl_restore_discipline callee` (strip_assume_tac o REWRITE_RULE [inl_restore_discipline_def]) >>
  `?so sa sm v. extend_restore_ok callee.fn_blocks so sa sm sc sr /\
    inl_restore_confined callee so sa sm sc sr /\ (EL sa so.bb_instructions).inst_outputs = [v] /\
    inl_restore_redefined_before_use callee sc sr (pointer_derived_vars callee {v})` by metis_tac[] >>
  drule_all inl_restore_nub_window >> strip_tac >>
  `ALL_DISTINCT (MAP (\bb. STRCAT (inline_prefix ist.is_inline_count) bb.bb_label) (nub sm))` by
    (`ALL_DISTINCT (fn_labels callee) /\ EVERY (\bb. MEM bb callee.fn_blocks) (nub sm)` by
       (fs[extend_restore_ok_def, LET_THM] >>
        `o1_fn_shape (reachable_ctx C) callee` by
          (fs[inliner_shape_ok_def, o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
        fs[o1_fn_shape_def, fn_shape_ok_def, wf_function_def]) >>
     irule ALL_DISTINCT_MAP_INJ >> fs[EVERY_MEM, stringTheory.STRCAT_11] >>
     metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block]) >>
  qpat_x_assum `extend_restore_ok callee.fn_blocks so sa sm sc sr` kall_tac >>
  qpat_x_assum `inl_restore_confined callee so sa sm sc sr` kall_tac >>
  drule_all inl_restore_splice_callee_window >> strip_tac >>
  `ALL_DISTINCT tmids` by metis_tac[ALL_DISTINCT_MAP] >>
  `ALL_DISTINCT (nub sm)` by simp[] >>
  drule_all inl_restore_splice_callee_confined >> strip_tac >>
  `inst.inst_operands = (EL tr tclosing.bb_instructions).inst_operands` by fs[inline_inst_fields_def] >>
  `inst = EL tr tclosing.bb_instructions` by metis_tac[inl_restore_unique_confined_restore] >>
  `MEM tclosing out.fn_blocks /\ tr < LENGTH tclosing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  `tclosing = closing /\ tr = r` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
  metis_tac[]
QED

Definition inl_restore_unwritten_interval_def:
  inl_restore_unwritten_interval bb v lo hi <=>
    lo <= hi /\ hi <= LENGTH bb.bb_instructions /\
    !k. lo <= k /\ k < hi ==> ~MEM v (EL k bb.bb_instructions).inst_outputs
End

Definition inl_restore_unwritten_jump_def:
  inl_restore_unwritten_jump fn v (lbl,k) next <=>
    ?bb dst. lookup_block lbl fn.fn_blocks = SOME bb /\
      k < LENGTH bb.bb_instructions /\
      inl_restore_unwritten_interval bb v k (LENGTH bb.bb_instructions) /\
      MEM dst (extend_window_targets (LAST bb.bb_instructions)) /\
      next = (dst,0)
End

Theorem inl_restore_interval_append[local]:
  inl_restore_unwritten_interval bb v lo hi /\
  inl_restore_unwritten_interval bb v hi end_index ==>
  inl_restore_unwritten_interval bb v lo end_index
Proof
  fs[inl_restore_unwritten_interval_def] >> rpt strip_tac >>
  Cases_on `k < hi` >> fs[NOT_LESS] >> res_tac
QED

Theorem inl_restore_interval_step[local]:
  k < LENGTH bb.bb_instructions /\ ~MEM v (EL k bb.bb_instructions).inst_outputs ==>
  inl_restore_unwritten_interval bb v k (SUC k)
Proof
  simp[inl_restore_unwritten_interval_def] >> rpt strip_tac >>
  rename1 `idx < SUC k` >>
  `idx = k` by decide_tac >> gvs[]
QED

Theorem inl_restore_unwritten_path_to_jumps:
  EVERY bb_well_formed fn.fn_blocks /\
  RTC (inl_restore_unwritten_edge fn v) start target ==>
  case target of (lbl,k) =>
    ?lo. RTC (inl_restore_unwritten_jump fn v) start (lbl,lo) /\
      (lo = k \/ ?bb. lookup_block lbl fn.fn_blocks = SOME bb /\
        inl_restore_unwritten_interval bb v lo k)
Proof
  strip_tac >>
  pop_assum mp_tac >> qid_spec_tac `target` >> qid_spec_tac `start` >>
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >>
  rpt conj_tac
  >- (PairCases >> simp[] >> metis_tac[RTC_REFL])
  >- (rpt gen_tac >> PairCases_on `target` >> PairCases_on `target'` >>
      simp[inl_restore_unwritten_edge_def, get_instruction_def, AllCaseEqs()] >>
      disch_then (CONJUNCTS_THEN2
        (Q.X_CHOOSE_THEN `lo` (CONJUNCTS_THEN2 assume_tac assume_tac))
        strip_assume_tac) >>
      rename1 `lookup_block prev_label fn.fn_blocks = SOME bb` >>
      rename1 `prev_index < LENGTH bb.bb_instructions` >>
      `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
      `bb_well_formed bb` by fs[EVERY_MEM] >>
      `inl_restore_unwritten_interval bb v lo prev_index` by
        (fs[inl_restore_unwritten_interval_def] >> metis_tac[LESS_EQ_REFL, LESS_IMP_LESS_OR_EQ]) >>
      `inl_restore_unwritten_interval bb v lo (SUC prev_index)` by
        metis_tac[inl_restore_interval_step, inl_restore_interval_append] >>
      Cases_on `is_terminator (EL prev_index bb.bb_instructions).inst_opcode` >> gvs[]
      >- (`prev_index = PRE (LENGTH bb.bb_instructions) /\ SUC prev_index = LENGTH bb.bb_instructions` by
            (fs[bb_well_formed_def] >> rpt strip_tac >> res_tac >> decide_tac) >>
          `EL prev_index bb.bb_instructions = LAST bb.bb_instructions` by
            (fs[bb_well_formed_def] >> metis_tac[LAST_EL]) >>
          qexists_tac `0` >> simp[] >>
          `inl_restore_unwritten_jump fn v (prev_label,lo) (target'0,0)` by
            (`lo < LENGTH bb.bb_instructions` by
                (fs[inl_restore_unwritten_interval_def] >> decide_tac) >>
             fs[inl_restore_unwritten_jump_def]) >>
          metis_tac[RTC_RULES_RIGHT1]) >>
      metis_tac[])
QED

Theorem inl_restore_unwritten_interval_path:
  lookup_block lbl fn.fn_blocks = SOME bb /\ bb_well_formed bb /\
  hi < LENGTH bb.bb_instructions /\ inl_restore_unwritten_interval bb v lo hi ==>
  RTC (inl_restore_unwritten_edge fn v) (lbl,lo) (lbl,hi)
Proof
  qid_spec_tac `hi` >> Induct >>
  simp[inl_restore_unwritten_interval_def] >>
  rpt strip_tac >>
  Cases_on `lo = SUC hi` >> simp[] >>
  `lo <= hi /\ hi < LENGTH bb.bb_instructions` by decide_tac >>
  `RTC (inl_restore_unwritten_edge fn v) (lbl,lo) (lbl,hi)` by
    (first_x_assum irule >> simp[inl_restore_unwritten_interval_def] >>
     rpt strip_tac >> res_tac) >>
  `~is_terminator (EL hi bb.bb_instructions).inst_opcode` by
    (fs[bb_well_formed_def] >> rpt strip_tac >> res_tac >> decide_tac) >>
  `inl_restore_unwritten_edge fn v (lbl,hi) (lbl,SUC hi)` by
    (simp[inl_restore_unwritten_edge_def, get_instruction_def] >> res_tac) >>
  metis_tac[RTC_RULES_RIGHT1]
QED

Theorem inl_restore_unwritten_jump_path:
  EVERY bb_well_formed fn.fn_blocks /\
  inl_restore_unwritten_jump fn v from_pos to_pos ==>
  RTC (inl_restore_unwritten_edge fn v) from_pos to_pos
Proof
  PairCases_on `from_pos` >> PairCases_on `to_pos` >>
  simp[inl_restore_unwritten_jump_def] >> rpt strip_tac >> gvs[] >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `bb_well_formed bb` by fs[EVERY_MEM] >>
  qabbrev_tac `hi = PRE (LENGTH bb.bb_instructions)` >>
  `from_pos1 <= hi /\ hi < LENGTH bb.bb_instructions` by
    (fs[Abbr `hi`] >> decide_tac) >>
  `inl_restore_unwritten_interval bb v from_pos1 hi` by
    (fs[inl_restore_unwritten_interval_def] >> metis_tac[LESS_TRANS]) >>
  `RTC (inl_restore_unwritten_edge fn v) (from_pos0,from_pos1) (from_pos0,hi)` by
    metis_tac[inl_restore_unwritten_interval_path] >>
  `EL hi bb.bb_instructions = LAST bb.bb_instructions` by
    fs[Abbr `hi`, bb_well_formed_def, LAST_EL] >>
  `~MEM v (EL hi bb.bb_instructions).inst_outputs` by
    fs[inl_restore_unwritten_interval_def] >>
  `inl_restore_unwritten_edge fn v (from_pos0,hi) (to_pos0,0)` by
    fs[inl_restore_unwritten_edge_def, get_instruction_def, bb_well_formed_def] >>
  metis_tac[RTC_RULES_RIGHT1]
QED

Theorem inl_restore_unwritten_jumps_path:
  EVERY bb_well_formed fn.fn_blocks /\
  RTC (inl_restore_unwritten_jump fn v) u w ==>
  RTC (inl_restore_unwritten_edge fn v) u w
Proof
  strip_tac >> pop_assum mp_tac >>
  qid_spec_tac `w` >> qid_spec_tac `u` >>
  ho_match_mp_tac RTC_INDUCT >>
  metis_tac[inl_restore_unwritten_jump_path, RTC_TRANSITIVE, transitive_def, RTC_REFL]
QED

Theorem inl_restore_jump_cfg[local]:
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
    fn.fn_blocks /\ inl_restore_unwritten_jump fn v (lbl,k) (dst,j) ==>
  fn_cfg_edge fn lbl dst /\
  ?bb. lookup_block lbl fn.fn_blocks = SOME bb /\
    inl_restore_unwritten_interval bb v k (LENGTH bb.bb_instructions)
Proof
  strip_tac >> fs[inl_restore_unwritten_jump_def] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  fs[EVERY_MEM, fn_cfg_edge_def, bb_succs_def] >>
  qexists_tac `bb` >> res_tac >> Cases_on `bb.bb_instructions` >> fs[MEM_nub]
QED

Theorem inl_restore_unwritten_jump_trace:
  ALL_DISTINCT (fn_labels fn) /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      fn.fn_blocks /\
  RTC (inl_restore_unwritten_jump fn v) (entry,0) stop ==>
  case stop of (lbl,k) =>
    k = 0 /\ ?path. is_fn_path fn path /\ path <> [] /\
      HD path = entry /\ LAST path = lbl /\ ~inline_da_past fn path v
Proof
  strip_tac >> pop_assum mp_tac >> qid_spec_tac `stop` >>
  ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >>
  conj_tac
  >- (simp[inline_da_past_def] >> qexists_tac `[entry]` >> simp[is_fn_path_def, FRONT_DEF]) >>
  rpt gen_tac >> PairCases_on `stop` >> PairCases_on `stop'` >>
  simp[] >> rpt strip_tac >> gvs[] >>
  rename1 `inl_restore_unwritten_jump fn v (LAST path,0) (final_label,idx)` >>
  `idx = 0` by fs[inl_restore_unwritten_jump_def] >>
  drule_all inl_restore_jump_cfg >> strip_tac >>
  qexists_tac `path ++ [final_label]` >>
  simp[LAST_APPEND, HD_APPEND_NOT_NIL,
       SIMP_RULE bool_ss [SNOC_APPEND] cfgNormSupplySimTheory.supply_path_snoc,
       SIMP_RULE bool_ss [SNOC_APPEND] FRONT_SNOC] >>
  CCONTR_TAC >>
  qpat_x_assum `~~inline_da_past fn _ v`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inline_da_past_def, inline_da_local_def,
      SIMP_RULE bool_ss [SNOC_APPEND] FRONT_SNOC]) >>
  rename1 `MEM pred.bb_label path` >>
  `pred.bb_label = LAST path \/ MEM pred.bb_label (FRONT path)` by
    (qpat_assum `MEM pred.bb_label path` mp_tac >>
     metis_tac[APPEND_FRONT_LAST, MEM_APPEND, MEM])
  >~ [`MEM pred.bb_label (FRONT path)`]
  >- (qpat_x_assum `~inline_da_past fn path v` mp_tac >>
      simp[inline_da_past_def, inline_da_local_def] >> metis_tac[]) >>
  `pred = bb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def, optionTheory.SOME_11] >>
  gvs[inl_restore_unwritten_interval_def]
QED

Theorem inl_restore_entry_unwritten_no_read:
  wf_function fn /\ fn_defs_reach_uses fn /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      fn.fn_blocks /\
  fn_entry_label fn = SOME entry /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  get_instruction bb k = SOME inst /\ inst.inst_opcode <> PHI /\
  RTC (inl_restore_unwritten_edge fn v) (entry,0) (lbl,k) ==>
  ~MEM (Var v) inst.inst_operands
Proof
  strip_tac >>
  `EVERY bb_well_formed fn.fn_blocks` by fs[EVERY_MEM] >>
  drule_all inl_restore_unwritten_path_to_jumps >> simp[] >>
  disch_then (Q.X_CHOOSE_THEN `lo` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all inl_restore_unwritten_jump_trace >> simp[] >> strip_tac >>
  `~inline_da_local bb k v` by
    (Cases_on `lo = k` >> fs[inline_da_local_def, inl_restore_unwritten_interval_def] >>
     metis_tac[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  `inline_da_entry_path fn path bb.bb_label` by simp[inline_da_entry_path_def] >>
  fs[get_instruction_def, AllCaseEqs()] >>
  metis_tac[inline_da_source_use]
QED

Theorem inl_restore_rewrite_nonreturn_positions[local]:
  !xs k.
    EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) xs ==>
    LENGTH (FST (rewrite_inline_insts args outs ret xs k)) = LENGTH xs /\
    MAP (\i. i.inst_outputs) (FST (rewrite_inline_insts args outs ret xs k)) =
      MAP (\i. i.inst_outputs) xs /\
    !j. j < LENGTH xs /\ ~is_param_opcode (EL j xs).inst_opcode ==>
      EL j (FST (rewrite_inline_insts args outs ret xs k)) = EL j xs
Proof
  Induct >> simp[rewrite_inline_insts_def, pairTheory.UNCURRY] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `is_param_opcode h.inst_opcode` >>
  Cases_on `k < LENGTH args` >>
  simp[rewrite_inline_inst_def] >>
  rpt strip_tac >> Cases_on `j` >> fs[] >> metis_tac[]
QED

Theorem inl_restore_clone_prefix_positions:
  inline_da_clone_layout p labs args outs ret bb tb /\
  n <= LENGTH bb.bb_instructions /\
  EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) (TAKE n bb.bb_instructions) ==>
  n <= LENGTH tb.bb_instructions /\
  (n = LENGTH bb.bb_instructions ==> LENGTH tb.bb_instructions = n) /\
  !j. j < n ==>
      (EL j tb.bb_instructions).inst_outputs = MAP (\v. STRCAT p v) (EL j bb.bb_instructions).inst_outputs /\
      (~is_param_opcode (EL j bb.bb_instructions).inst_opcode ==>
       inline_inst_fields (EL j tb.bb_instructions) =
       inline_inst_fields (clone_instruction p labs (EL j bb.bb_instructions)))
Proof
  strip_tac >>
  qabbrev_tac `xs = MAP (clone_instruction p labs) (TAKE n bb.bb_instructions)` >>
  `EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) xs /\ LENGTH xs = n` by
    fs[Abbr `xs`, EVERY_MAP, clone_instruction_def, combinTheory.o_DEF] >>
  drule inl_restore_rewrite_nonreturn_positions >>
  disch_then (qspecl_then [`ret`, `outs`, `args`, `0`] strip_assume_tac) >>
  `MAP (clone_instruction p labs) bb.bb_instructions =
    xs ++ MAP (clone_instruction p labs) (DROP n bb.bb_instructions)` by
    (simp[Abbr `xs`] >> PURE_REWRITE_TAC [GSYM MAP_APPEND, TAKE_DROP] >> REFL_TAC) >>
  fs[inline_da_clone_layout_def, rewrite_inline_insts_append, MAP_APPEND] >>
  `n <= LENGTH tb.bb_instructions` by
    (qpat_x_assum `MAP _ tb.bb_instructions = _` (mp_tac o AP_TERM (Term `LENGTH : (opcode # operand list # string list) list -> num`)) >>
     simp[]) >>
  simp[] >> conj_tac
  >- (strip_tac >>
      qpat_assum `MAP _ tb.bb_instructions = _`
        (mp_tac o AP_TERM (Term `LENGTH : (opcode # operand list # string list) list -> num`)) >>
      simp[DROP_LENGTH_NIL, rewrite_inline_insts_def]) >>
  rpt strip_tac >>
  `inline_inst_fields (EL j tb.bb_instructions) =
   inline_inst_fields (EL j (FST (rewrite_inline_insts args outs ret xs 0)))` by
    (qpat_x_assum `MAP _ tb.bb_instructions = _` (mp_tac o REWRITE_RULE [LIST_EQ_REWRITE]) >>
     simp[EL_MAP, EL_APPEND1]) >>
  `EL j xs = clone_instruction p labs (EL j bb.bb_instructions)` by
    simp[Abbr `xs`, EL_MAP, EL_TAKE] >>
  rpt conj_tac
  >- (qpat_x_assum `MAP (\i. i.inst_outputs) _ = _` (mp_tac o AP_TERM (Term `EL j : string list list -> string list`)) >>
      fs[EL_MAP, inline_inst_fields_def, clone_instruction_def, ETA_AX]) >>
  rpt strip_tac >> fs[clone_instruction_def] >> metis_tac[]
QED

Theorem inl_restore_nonreturn_prefix[local]:
  bb_well_formed bb ==>
  EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP)
    (TAKE (PRE (LENGTH bb.bb_instructions)) bb.bb_instructions) /\
  (~inline_cfg_returns bb ==>
   EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) bb.bb_instructions)
Proof
  simp[bb_well_formed_def, EVERY_MEM, MEM_EL, LENGTH_TAKE, EL_TAKE,
       inline_cfg_returns_def, LAST_EL] >>
  rpt strip_tac >>
  rename1 `idx < _` >>
  `idx < LENGTH bb.bb_instructions` by decide_tac >>
  `is_terminator (EL idx bb.bb_instructions).inst_opcode` by gvs[is_terminator_def, EL_TAKE] >>
  `idx = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >>
  gvs[GSYM LAST_EL]
QED

Theorem inl_restore_clone_interval_to_source:
  inline_da_clone_layout p labs args outs ret bb tb /\
  bb_well_formed bb /\ hi <= LENGTH bb.bb_instructions /\
  (inline_cfg_returns bb ==> hi < LENGTH bb.bb_instructions) /\
  inl_restore_unwritten_interval tb (STRCAT p x) lo hi ==>
  inl_restore_unwritten_interval bb x lo hi
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) (TAKE hi bb.bb_instructions)` by
    (drule inl_restore_nonreturn_prefix >> strip_tac >>
     Cases_on `inline_cfg_returns bb`
     >- (`hi <= PRE (LENGTH bb.bb_instructions)` by (fs[] >> decide_tac) >>
         simp[EVERY_MEM] >> rpt strip_tac >>
         `MEM i (TAKE (PRE (LENGTH bb.bb_instructions)) bb.bb_instructions)` by
           metis_tac[rich_listTheory.TAKE_TAKE_T, MEM_TAKE] >>
         fs[EVERY_MEM] >> metis_tac[]) >>
     fs[EVERY_MEM] >> metis_tac[MEM_TAKE]) >>
  drule_all inl_restore_clone_prefix_positions >> strip_tac >>
  fs[inl_restore_unwritten_interval_def] >>
  rpt strip_tac >> res_tac >>
  fs[MEM_MAP] >> metis_tac[]
QED

Theorem inl_restore_callee_jump_projection[local]:
  inline_cfg_namespace caller callee cut ret p entry /\
  inline_cfg_edges caller callee out cut ret p entry
      (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
  wf_function callee /\ ALL_DISTINCT (fn_labels out) /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      callee.fn_blocks /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      out.fn_blocks /\
  (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs ret bb tb) /\
  MEM lbl (fn_labels callee) /\
  inl_restore_unwritten_jump out (STRCAT p x) (STRCAT p lbl,k) (dst,j) ==>
  dst = ret \/ ?dest. MEM dest (fn_labels callee) /\ dst = STRCAT p dest /\
    inl_restore_unwritten_jump callee x (lbl,k) (dest,j)
Proof
  strip_tac >>
  drule_all inl_restore_jump_cfg >> strip_tac >>
  rename1 `lookup_block (STRCAT p lbl) out.fn_blocks = SOME tb` >>
  `?bb. lookup_block lbl callee.fn_blocks = SOME bb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def, MEM_MAP, wf_function_def] >>
  `MEM bb callee.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  `inline_da_clone_layout p (fn_labels callee) args outs ret bb tb` by
    (qpat_x_assum `!bb. MEM bb callee.fn_blocks ==> _` drule >> strip_tac >>
     fs[inline_da_clone_layout_def] >>
     metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def, optionTheory.SOME_11]) >>
  `bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
      get_successors (LAST bb.bb_instructions)` by fs[EVERY_MEM] >>
  `~MEM (STRCAT p lbl) (fn_labels caller) /\ STRCAT p lbl <> ret` by
    fs[inline_cfg_namespace_def] >>
  qpat_x_assum `inline_cfg_edges _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [inline_cfg_edges_def]) >>
  disch_then (qspecl_then [`STRCAT p lbl`, `dst`] mp_tac) >>
  simp[stringTheory.STRCAT_11] >>
  `cut <> STRCAT p lbl /\ STRCAT p lbl <> cut` by
    (fs[inline_cfg_namespace_def] >> metis_tac[]) >>
  `!d. ~fn_cfg_edge caller (STRCAT p lbl) d` by
    metis_tac[inline_cfg_edge_labels, inline_cfg_namespace_def] >>
  simp[] >> Cases_on `inline_cfg_returns bb` >> simp[] >>
  rpt strip_tac >>
  rename1 `fn_cfg_edge callee lbl dest` >>
  disj2_tac >> qexists_tac `dest` >>
  `MEM dest (fn_labels callee)` by
    metis_tac[inline_cfg_edge_labels, wf_function_def] >>
  `EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP)
      (TAKE (LENGTH bb.bb_instructions) bb.bb_instructions)` by
    fs[inl_restore_nonreturn_prefix, TAKE_LENGTH_ID] >>
  mp_tac (Q.INST [`n` |-> `LENGTH bb.bb_instructions`, `labs` |-> `fn_labels callee`]
    inl_restore_clone_prefix_positions) >>
  simp[] >> strip_tac >>
  `inl_restore_unwritten_interval bb x k (LENGTH bb.bb_instructions)` by
    (irule inl_restore_clone_interval_to_source >> simp[] >> metis_tac[]) >>
  `k < LENGTH bb.bb_instructions /\ j = 0` by
    fs[inl_restore_unwritten_jump_def] >>
  `MEM dest (bb_succs bb)` by
    metis_tac[cfgNormSupplySimTheory.fn_cfg_edge_member_label, wf_function_def] >>
  fs[inl_restore_unwritten_jump_def, bb_succs_def, bb_well_formed_def] >>
  Cases_on `bb.bb_instructions` >> fs[MEM_nub]
QED

Theorem inl_restore_into_callee[local]:
  inline_cfg_namespace caller callee cut ret p entry /\
  inline_cfg_edges caller callee out cut ret p entry exits /\
  MEM dest (fn_labels callee) /\ fn_cfg_edge out start (STRCAT p dest) /\
  (!lbl. MEM lbl (fn_labels callee) ==> start <> STRCAT p lbl) ==>
  dest = entry
Proof
  strip_tac >>
  qpat_x_assum `inline_cfg_edges _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [inline_cfg_edges_def]) >>
  disch_then (qspecl_then [`start`, `STRCAT p dest`] mp_tac) >>
  fs[inline_cfg_namespace_def, stringTheory.STRCAT_11] >>
  metis_tac[inline_cfg_edge_labels]
QED

Theorem inl_restore_callee_jumps_projection:
  inline_cfg_namespace caller callee cut ret p entry /\
  inline_cfg_edges caller callee out cut ret p entry
    (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
  wf_function callee /\ ALL_DISTINCT (fn_labels out) /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      callee.fn_blocks /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      out.fn_blocks /\
  (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs ret bb tb) /\
  RTC (inl_restore_unwritten_jump out (STRCAT p x)) (STRCAT p start,lo) pos ==>
  !lbl k. MEM lbl (fn_labels callee) /\ pos = (STRCAT p lbl,k) ==>
    RTC (inl_restore_unwritten_jump callee x) (start,lo) (lbl,k) \/
    RTC (inl_restore_unwritten_jump callee x) (entry,0) (lbl,k)
Proof
  strip_tac >> pop_assum mp_tac >> qid_spec_tac `pos` >>
  ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> conj_tac
  >- simp[stringTheory.STRCAT_11] >>
  rpt gen_tac >>
  PairCases_on `pos` >> PairCases_on `pos'` >>
  rpt strip_tac >> gvs[] >>
  rename1 `inl_restore_unwritten_jump out (STRCAT p x) (old_label,old_index) (STRCAT p lbl,k)` >>
  Cases_on `?src. MEM src (fn_labels callee) /\ old_label = STRCAT p src`
  >- (gvs[] >>
      drule_all inl_restore_callee_jump_projection >> simp[] >>
      fs[inline_cfg_namespace_def, stringTheory.STRCAT_11] >>
      metis_tac[RTC_RULES_RIGHT1]) >>
  drule_all inl_restore_jump_cfg >> strip_tac >>
  `lbl = entry` by metis_tac[inl_restore_into_callee] >>
  `k = 0` by fs[inl_restore_unwritten_jump_def] >>
  simp[]
QED

Theorem inl_restore_rewrite_read_position[local]:
  !xs k j.
    ~MEM (Var v) args /\
    EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
      ~MEM (Var v) i.inst_operands) xs /\
    EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) (FRONT xs) /\
    j < LENGTH (FST (rewrite_inline_insts args outs ret xs k)) /\
    MEM (Var v) (EL j (FST (rewrite_inline_insts args outs ret xs k))).inst_operands ==>
    j < LENGTH xs /\ EL j (FST (rewrite_inline_insts args outs ret xs k)) = EL j xs /\
    MEM (Var v) (EL j xs).inst_operands /\
    ~is_param_opcode (EL j xs).inst_opcode /\
    (EL j xs).inst_opcode <> RET /\ (EL j xs).inst_opcode <> RETFMP
Proof
  Induct >> simp[rewrite_inline_insts_def, pairTheory.UNCURRY] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = RET \/ h.inst_opcode = RETFMP`
  >- (`xs = []` by (Cases_on `xs` >> fs[FRONT_DEF] >> metis_tac[]) >>
      `FILTER (\i. MEM (Var v) i.inst_operands)
          (FST (rewrite_inline_insts args outs ret [h] k)) = []` by
        (irule EQ_TRANS >>
         qexists_tac `FILTER (\i. MEM (Var v) i.inst_operands) [h]` >>
         conj_tac >- (irule inl_restore_rewrite_reads >> simp[] >> metis_tac[]) >>
         fs[] >> metis_tac[]) >>
      `MEM (EL j (FST (rewrite_inline_insts args outs ret [h] k)))
          (FILTER (\i. MEM (Var v) i.inst_operands) (FST (rewrite_inline_insts args outs ret [h] k)))` by
        (simp[MEM_FILTER] >> fs[rewrite_inline_insts_def, pairTheory.UNCURRY] >>
         metis_tac[EL_MEM]) >>
      gvs[]) >>
  `EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) (FRONT xs)` by
    (Cases_on `xs` >> fs[FRONT_DEF]) >>
  Cases_on `is_param_opcode h.inst_opcode` >>
  Cases_on `k < LENGTH args` >>
  fs[rewrite_inline_inst_def] >>
  Cases_on `j` >> gvs[EL_MEM, ADD1, LESS_MONO_EQ] >> metis_tac[]
QED

Theorem inl_restore_clone_read_position:
  inline_da_clone_layout p labs args outs ret bb tb /\
  bb_well_formed bb /\ ~MEM (Var (STRCAT p x)) args /\
  EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
    ~MEM (Var x) i.inst_operands) bb.bb_instructions /\
  j < LENGTH tb.bb_instructions /\
  MEM (Var (STRCAT p x)) (EL j tb.bb_instructions).inst_operands ==>
  j < LENGTH bb.bb_instructions /\ MEM (Var x) (EL j bb.bb_instructions).inst_operands /\
  ~(inline_cfg_returns bb /\ j = PRE (LENGTH bb.bb_instructions)) /\
  inline_inst_fields (EL j tb.bb_instructions) =
    inline_inst_fields (clone_instruction p labs (EL j bb.bb_instructions))
Proof
  strip_tac >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  drule inl_restore_nonreturn_prefix >> strip_tac >>
  qabbrev_tac `xs = MAP (clone_instruction p labs) bb.bb_instructions` >>
  qabbrev_tac `ys = FST (rewrite_inline_insts args outs ret xs 0)` >>
  `EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
    ~MEM (Var (STRCAT p x)) i.inst_operands) xs` by
    fs[Abbr `xs`, EVERY_MAP, combinTheory.o_DEF, clone_instruction_def,
       inline_da_clone_operand_var, stringTheory.STRCAT_11] >>
  `EVERY (\i. i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) (FRONT xs)` by
    (Cases_on `bb.bb_instructions` >>
     fs[Abbr `xs`, Abbr `ys`, FRONT_DEF, EVERY_MAP, GSYM MAP_TAKE, combinTheory.o_DEF,
        clone_instruction_def, rich_listTheory.FRONT_BY_TAKE]) >>
  `MAP inline_inst_fields tb.bb_instructions = MAP inline_inst_fields ys` by
    fs[inline_da_clone_layout_def, GSYM markerTheory.Abbrev_def] >>
  `j < LENGTH ys` by metis_tac[LENGTH_MAP] >>
  `inline_inst_fields (EL j tb.bb_instructions) = inline_inst_fields (EL j ys)` by
    (
     qpat_x_assum `MAP _ tb.bb_instructions = _`
       (mp_tac o AP_TERM (Term `EL j : (opcode # operand list # string list) list ->
         (opcode # operand list # string list)`)) >>
     simp[EL_MAP]) >>
  `MEM (Var (STRCAT p x)) (EL j ys).inst_operands` by fs[inline_inst_fields_def] >>
  mp_tac (Q.INST [`v` |-> `STRCAT p x`] inl_restore_rewrite_read_position) >>
  disch_then (qspecl_then [`xs`, `0`, `j`] mp_tac) >>
  simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
  fs[Abbr `xs`, EL_MAP, clone_instruction_def, inline_da_clone_operand_var,
     stringTheory.STRCAT_11, inline_cfg_returns_def] >>
  strip_tac >> gvs[EL_MAP, clone_instruction_def, GSYM LAST_EL]
QED

Theorem inl_restore_callee_read_after_restore:
  inline_cfg_namespace caller callee cut ret p entry /\
  inline_cfg_edges caller callee out cut ret p entry
    (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
  wf_function callee /\ fn_defs_reach_uses callee /\ ALL_DISTINCT (fn_labels out) /\
  fn_entry_label callee = SOME entry /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      callee.fn_blocks /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      out.fn_blocks /\
  (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs ret bb tb) /\
  ~MEM (Var (STRCAT p x)) args /\
  EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
    ~MEM (Var x) i.inst_operands) (fn_insts callee) /\
  inl_restore_redefined_before_use callee closing r roots /\ x IN roots /\
  MEM lbl (fn_labels callee) /\
  RTC (inl_restore_unwritten_edge out (STRCAT p x))
    (STRCAT p closing.bb_label,SUC r) (STRCAT p lbl,k) /\
  lookup_block (STRCAT p lbl) out.fn_blocks = SOME tb /\ get_instruction tb k = SOME inst /\
  inst.inst_opcode <> PHI ==>
  ~MEM (Var (STRCAT p x)) inst.inst_operands
Proof
  strip_tac >>
  `EVERY bb_well_formed out.fn_blocks /\ EVERY bb_well_formed callee.fn_blocks` by fs[EVERY_MEM] >>
  drule_all inl_restore_unwritten_path_to_jumps >> simp[] >>
  disch_then (Q.X_CHOOSE_THEN `lo` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  `?bb. lookup_block lbl callee.fn_blocks = SOME bb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def, MEM_MAP, wf_function_def] >>
  `MEM bb callee.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  `inline_da_clone_layout p (fn_labels callee) args outs ret bb tb` by
    (qpat_x_assum `!bb. MEM bb callee.fn_blocks ==> _` drule >> strip_tac >>
     fs[inline_da_clone_layout_def] >>
     metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def, optionTheory.SOME_11]) >>
  `EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
    ~MEM (Var x) i.inst_operands) bb.bb_instructions` by
    (fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >> metis_tac[]) >>
  CCONTR_TAC >>
  `k < LENGTH tb.bb_instructions /\ EL k tb.bb_instructions = inst` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `MEM (Var (STRCAT p x)) (EL k tb.bb_instructions).inst_operands` by fs[] >>
  `bb_well_formed bb` by fs[EVERY_MEM] >>
  mp_tac (Q.INST [`j` |-> `k:num`, `labs` |-> `fn_labels callee`] inl_restore_clone_read_position) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `RTC (inl_restore_unwritten_edge callee x) (lbl,lo) (lbl,k)` by
    (Cases_on `lo = k` >> simp[] >>
     `inl_restore_unwritten_interval tb (STRCAT p x) lo k` by fs[] >>
     `inl_restore_unwritten_interval bb x lo k` by
       (irule inl_restore_clone_interval_to_source >> simp[] >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
     metis_tac[inl_restore_unwritten_interval_path]) >>
  `get_instruction bb k = SOME (EL k bb.bb_instructions)` by simp[get_instruction_def] >>
  ` (EL k bb.bb_instructions).inst_opcode <> PHI` by
    (fs[inline_inst_fields_def, clone_instruction_def] >> metis_tac[]) >>
  Q.SUBGOAL_THEN `RTC (inl_restore_unwritten_jump callee x) (closing.bb_label,SUC r) (lbl,lo) \/
    RTC (inl_restore_unwritten_jump callee x) (entry,0) (lbl,lo)` ASSUME_TAC
  >- (mp_tac (Q.INST [`start` |-> `closing.bb_label`, `lo` |-> `SUC r`,
       `pos` |-> `(STRCAT p lbl,lo)`] inl_restore_callee_jumps_projection) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`lbl`, `lo`] mp_tac) >> simp[]) >>
  qpat_x_assum `RTC (inl_restore_unwritten_jump callee x) _ _ \/ _` strip_assume_tac
  >- (`RTC (inl_restore_unwritten_edge callee x) (closing.bb_label,SUC r) (lbl,k)` by
        metis_tac[inl_restore_unwritten_jumps_path, RTC_TRANSITIVE, transitive_def] >>
      fs[inl_restore_redefined_before_use_def] >> metis_tac[]) >>
  `RTC (inl_restore_unwritten_edge callee x) (entry,0) (lbl,k)` by
    metis_tac[inl_restore_unwritten_jumps_path, RTC_TRANSITIVE, transitive_def] >>
  metis_tac[inl_restore_entry_unwritten_no_read]
QED

Theorem inl_restore_confined_positions[local]:
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  inl_restore_confined fn opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME inst /\
  x IN pointer_derived_vars fn {v} /\ MEM (Var x) inst.inst_operands ==>
  inst.inst_opcode <> PHI /\ MEM bb (opening::closing::mids)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by
    (fs[get_instruction_def, AllCaseEqs()] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `inst = EL r closing.bb_instructions \/ MEM inst (inl_restore_interior opening a mids closing r)` by
    (fs[inl_restore_confined_def] >> metis_tac[]) >>
  `inst.inst_opcode <> PHI` by
    (fs[extend_restore_ok_def, LET_THM, GSYM inl_restore_interior_def, EVERY_MEM] >> metis_tac[]) >>
  simp[] >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
    EVERY (\bb. MEM bb fn.fn_blocks) mids /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  `?src. MEM src (opening::closing::mids) /\ MEM inst src.bb_instructions` by
    (Cases_on `opening = closing` >>
     fs[inl_restore_interior_def, MEM_APPEND, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_TAKE, MEM_DROP_IMP, MEM]) >>
  `MEM src fn.fn_blocks` by fs[EVERY_MEM] >>
  `?idx. idx < LENGTH src.bb_instructions /\ EL idx src.bb_instructions = inst` by
    metis_tac[MEM_EL] >>
  `bb = src` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
  fs[]
QED

Theorem inl_restore_callee_special_reads[local]:
  param_layout_ok callee /\
  extend_restore_ok callee.fn_blocks opening a mids closing r /\
  inl_restore_confined callee opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  x IN pointer_derived_vars callee {v} ==>
  EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
    ~MEM (Var x) i.inst_operands) (fn_insts callee)
Proof
  strip_tac >>
  drule_all inl_restore_window_interior_ordinary >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  `(EL r closing.bb_instructions).inst_opcode = SETFMP` by fs[extend_restore_ok_def, LET_THM] >>
  `i <> EL r closing.bb_instructions` by (CCONTR_TAC >> gvs[is_param_opcode_def]) >>
  fs[inl_restore_confined_def] >> metis_tac[]
QED

Theorem inl_restore_fresh_invoke_args[local]:
  inliner_site_fresh C ist /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM call (fn_insts caller) ==>
  ~MEM (Var (STRCAT (inline_prefix ist.is_inline_count) x))
    (rotate_invoke_ops call.inst_operands)
Proof
  strip_tac >>
  `!v. MEM (Var v) call.inst_operands ==> MEM v (cfgTransform$fn_all_vars caller)` by
    (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars]) >>
  Cases_on `call.inst_operands` >> fs[rotate_invoke_ops_def, MEM_APPEND] >>
  metis_tac[functionInlinerSiteFitFreshVarsTheory.inl_fit_reachable_var_fresh, MEM]
QED

Theorem inl_restore_splice_callee_redefined:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  extend_restore_ok callee.fn_blocks opening a mids closing r /\
  inl_restore_confined callee opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  inl_restore_redefined_before_use callee closing r (pointer_derived_vars callee {v}) /\
  extend_restore_ok out.fn_blocks topening ta tmids tclosing tr /\
  inl_restore_confined out topening ta tmids tclosing tr /\
  (EL ta topening.bb_instructions).inst_outputs =
    [STRCAT (inline_prefix ist.is_inline_count) v] /\
  topening.bb_label = STRCAT (inline_prefix ist.is_inline_count) opening.bb_label /\
  tclosing.bb_label = STRCAT (inline_prefix ist.is_inline_count) closing.bb_label /\
  MAP (\bb. bb.bb_label) tmids =
    MAP (\bb. STRCAT (inline_prefix ist.is_inline_count) bb.bb_label) mids ==>
  inl_restore_redefined_before_use out tclosing tr
    (pointer_derived_vars out {STRCAT (inline_prefix ist.is_inline_count) v})
Proof
  strip_tac >>
  drule_all inl_restore_clone_splice_layout >> strip_tac >>
  drule_all find_invoke_site_indices >> simp[] >> strip_tac >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  `o1_fn_shape (reachable_ctx C) callee /\ param_layout_ok callee /\
    fn_defs_reach_uses callee` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
  `wf_function callee /\ fn_inst_wf callee /\ EVERY inst_shape_ok (fn_insts callee) /\
    fn_entry_label callee = SOME (HD callee.fn_blocks).bb_label` by
    fs[o1_fn_shape_def, fn_shape_ok_def, wf_function_def, fn_has_entry_def,
       fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
  `EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      callee.fn_blocks /\
   EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      out.fn_blocks` by metis_tac[inl_restore_window_block_shape] >>
  `ALL_DISTINCT (fn_labels out) /\ ALL_DISTINCT (fn_labels callee)` by fs[wf_function_def] >>
  drule_all inl_restore_splice_callee_derived >> strip_tac >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `ret = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `call = EL i (EL b caller.fn_blocks).bb_instructions` >>
  qabbrev_tac `call_args = rotate_invoke_ops call.inst_operands` >>
  `MEM call (fn_insts caller)` by
    (simp[Abbr `call`, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `!x. ~MEM (Var (STRCAT p x)) call_args` by
    (simp[Abbr `call_args`, Abbr `p`] >> metis_tac[inl_restore_fresh_invoke_args]) >>
  `MEM closing callee.fn_blocks /\ r < LENGTH closing.bb_instructions /\
   MEM tclosing out.fn_blocks /\ tr < LENGTH tclosing.bb_instructions /\
   (EL tr tclosing.bb_instructions).inst_opcode = SETFMP /\
   (EL tr tclosing.bb_instructions).inst_operands = [Var (STRCAT p v)] /\
   (EL r closing.bb_instructions).inst_operands = [Var v]` by
    fs[extend_restore_ok_def, LET_THM] >>
  `tclosing = dest closing` by
    (qpat_x_assum `!bb. MEM bb callee.fn_blocks ==> _` drule >> strip_tac >>
     fs[inline_da_clone_layout_def] >> metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block]) >>
  `tr = r` by
    (`v IN pointer_derived_vars callee {v}` by simp[roots_in_pointer_derived_vars] >>
     `EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
        ~MEM (Var v) i.inst_operands) (fn_insts callee)` by metis_tac[inl_restore_callee_special_reads] >>
     `EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
        ~MEM (Var v) i.inst_operands) closing.bb_instructions` by
       (fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >> metis_tac[]) >>
     `inline_da_clone_layout p (fn_labels callee) call_args call.inst_outputs ret closing tclosing` by
       metis_tac[] >>
     `bb_well_formed closing` by fs[EVERY_MEM] >>
     `MEM (Var (STRCAT p v)) (EL tr tclosing.bb_instructions).inst_operands` by simp[] >>
     mp_tac (Q.INST [`j` |-> `tr:num`, `labs` |-> `fn_labels callee`,
       `x` |-> `v:string`, `bb` |-> `closing:basic_block`, `tb` |-> `tclosing:basic_block`,
       `args` |-> `call_args:operand list`, `outs` |-> `call.inst_outputs`] inl_restore_clone_read_position) >>
     impl_tac >- simp[] >> strip_tac >>
     ` (EL tr closing.bb_instructions).inst_opcode = SETFMP /\
        (EL tr closing.bb_instructions).inst_operands = [Var v]` by
       (fs[inline_inst_fields_def, clone_instruction_def] >>
        rename1 `Var (STRCAT p v) = clone_operand p _ op` >>
        Cases_on `op` >> gvs[clone_operand_def, AllCaseEqs(), stringTheory.STRCAT_11]) >>
     `MEM (EL tr closing.bb_instructions) (fn_insts callee)` by
       (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
     `EL tr closing.bb_instructions = EL r closing.bb_instructions` by
       metis_tac[inl_restore_unique_confined_restore] >>
     metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def]) >>
  simp[inl_restore_redefined_before_use_def] >> rpt strip_tac >>
  rename1 `w IN pointer_derived_vars out {STRCAT p v}` >>
  `?x. w = STRCAT p x /\ x IN pointer_derived_vars callee {v}` by
    fs[SUBSET_DEF, IN_IMAGE] >>
  `inst.inst_opcode <> PHI /\ MEM bb (topening::tclosing::tmids)` by
    metis_tac[inl_restore_confined_positions] >>
  `MEM bb.bb_label (MAP (\bb. bb.bb_label) (topening::tclosing::tmids))` by
    (irule (iffRL MEM_MAP) >> qexists_tac `bb` >> simp[]) >>
  `MEM bb.bb_label (MAP (STRCAT p) (opening.bb_label::closing.bb_label::MAP (\bb. bb.bb_label) mids))` by
    (qpat_x_assum `MEM bb.bb_label (MAP _ _)` mp_tac >>
     simp[MAP_MAP_o, combinTheory.o_DEF]) >>
  `?src. MEM src (fn_labels callee) /\ lbl = STRCAT p src` by
    (`bb.bb_label = lbl` by metis_tac[venomExecProofsTheory.lookup_block_label] >>
     fs[MEM_MAP, fn_labels_def, PULL_EXISTS, extend_restore_ok_def, LET_THM, EVERY_MEM] >>
     metis_tac[]) >>
  `EVERY (\i. (is_param_opcode i.inst_opcode \/ i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
      ~MEM (Var x) i.inst_operands) (fn_insts callee)` by metis_tac[inl_restore_callee_special_reads] >>
  `!b. MEM b callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
      inline_da_clone_layout p (fn_labels callee) call_args call.inst_outputs ret b tb` by metis_tac[] >>
  mp_tac (Q.INST [`cut` |-> `(EL b caller.fn_blocks).bb_label`,
    `entry` |-> `(HD callee.fn_blocks).bb_label`, `outs` |-> `call.inst_outputs`,
    `roots` |-> `pointer_derived_vars callee {v}`, `lbl` |-> `src:string`,
    `tb` |-> `bb:basic_block`, `args` |-> `call_args:operand list`] inl_restore_callee_read_after_restore) >>
  simp[] >> metis_tac[]
QED

Definition inl_restore_caller_pos_def:
  inl_restore_caller_pos caller cut ret i (lbl,k) =
    if lbl = ret then (cut,SUC i + k)
    else if MEM lbl (fn_labels caller) then (lbl,k)
    else (cut,i)
End

Theorem inl_restore_unwritten_interval_view[local]:
  inline_da_caller_view tb (TAKE n (DROP off bb.bb_instructions)) /\
  off + n <= LENGTH bb.bb_instructions /\
  inl_restore_unwritten_interval tb v lo hi ==>
  inl_restore_unwritten_interval bb v (off + lo) (off + hi)
Proof
  simp[inline_da_caller_view_def, inl_restore_unwritten_interval_def] >>
  strip_tac >>
  `n <= LENGTH bb.bb_instructions - off` by decide_tac >>
  `LENGTH tb.bb_instructions = n` by fs[LENGTH_TAKE_EQ, LENGTH_DROP, MIN_DEF] >>
  simp[] >> rpt strip_tac >>
  `lo <= k-off /\ k-off < hi /\ k-off < n /\ off + (k-off) = k` by decide_tac >>
  qpat_assum `MAP _ tb.bb_instructions = _`
    (mp_tac o AP_TERM (Term `EL (k-off) : string list list -> string list`)) >>
  simp[EL_MAP, EL_TAKE, EL_DROP, LENGTH_TAKE_EQ, LENGTH_DROP, MIN_DEF] >>
  metis_tac[]
QED

Theorem inl_restore_unwritten_interval_prefix[local]:
  MAP (\x. x.inst_outputs) tb.bb_instructions =
    MAP (\x. x.inst_outputs) (TAKE i bb.bb_instructions) ++ [extra] /\
  i < LENGTH bb.bb_instructions /\
  hi <= i /\
  inl_restore_unwritten_interval tb v lo hi ==>
  inl_restore_unwritten_interval bb v lo hi
Proof
  simp[inl_restore_unwritten_interval_def] >> strip_tac >>
  `hi <= LENGTH bb.bb_instructions` by decide_tac >>
  simp[] >> rpt strip_tac >>
  `LENGTH tb.bb_instructions = i+1` by
    (qpat_assum `MAP _ tb.bb_instructions = _`
      (mp_tac o AP_TERM (Term `LENGTH : string list list -> num`)) >>
     simp[LENGTH_TAKE_EQ, MIN_DEF]) >>
  `k < i /\ k < LENGTH tb.bb_instructions` by decide_tac >>
  qpat_assum `MAP _ tb.bb_instructions = _`
    (mp_tac o AP_TERM (Term `EL k : string list list -> string list`)) >>
  simp[EL_MAP, EL_APPEND1, LENGTH_TAKE_EQ, MIN_DEF, EL_TAKE] >> metis_tac[]
QED

Theorem inl_restore_unwritten_interval_view_suffix[local]:
  inline_da_caller_view tb (DROP off bb.bb_instructions) /\
  off <= LENGTH bb.bb_instructions /\
  inl_restore_unwritten_interval tb v lo hi ==>
  inl_restore_unwritten_interval bb v (off + lo) (off + hi)
Proof
  strip_tac >>
  mp_tac (Q.INST [`n` |-> `LENGTH bb.bb_instructions - off`]
    inl_restore_unwritten_interval_view) >>
  simp[TAKE_LENGTH_TOO_LONG, LENGTH_DROP] >> decide_tac
QED

Theorem inl_restore_caller_cfg_interval_jump[local]:
  ALL_DISTINCT (fn_labels fn) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  fn_cfg_edge fn lbl dst /\
  bb_well_formed bb /\
  extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions) /\
  lo < LENGTH bb.bb_instructions /\
  inl_restore_unwritten_interval bb v lo (LENGTH bb.bb_instructions) ==>
  inl_restore_unwritten_jump fn v (lbl,lo) (dst,0)
Proof
  simp[fn_cfg_edge_def, inl_restore_unwritten_jump_def] >> strip_tac >>
  rename1 `MEM src fn.fn_blocks` >>
  `src = bb` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block,
    venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_nub, bb_well_formed_def]
QED


Theorem inl_restore_lookup_unique[local]:
  ALL_DISTINCT (fn_labels fn) /\ MEM src fn.fn_blocks /\
  src.bb_label = lbl /\ lookup_block lbl fn.fn_blocks = SOME bb ==> src = bb
Proof
  metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block,
    venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label]
QED

Theorem inl_restore_caller_jump_projection[local]:
  inline_cfg_namespace caller callee split.bb_label ret p entry /\
  inline_cfg_edges caller callee out split.bb_label ret p entry
    (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
  wf_function caller /\ ALL_DISTINCT (fn_labels out) /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      caller.fn_blocks /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
      out.fn_blocks /\
  MEM split caller.fn_blocks /\ SUC i < LENGTH split.bb_instructions /\
  (EL i split.bb_instructions).inst_opcode = INVOKE /\
  inline_da_caller_layout out split i pre cont /\ cont.bb_label = ret /\
  inline_da_caller_view cont (DROP (SUC i) split.bb_instructions) /\
  (!bb. MEM bb caller.fn_blocks /\ bb <> split ==> ?tb.
    MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
    inline_da_caller_view tb bb.bb_instructions) /\
  (!lbl tb. lookup_block lbl out.fn_blocks = SOME tb /\
    ~MEM lbl (fn_labels caller) /\ lbl <> ret /\ fn_cfg_edge out lbl ret /\
    inl_restore_unwritten_interval tb v 0 (LENGTH tb.bb_instructions) ==>
    ~MEM v (EL i split.bb_instructions).inst_outputs) /\
  (MEM lbl (fn_labels caller) \/ lbl = ret \/ lo = 0) /\
  inl_restore_unwritten_jump out v (lbl,lo) (dst,k) ==>
  RTC (inl_restore_unwritten_edge caller v)
    (inl_restore_caller_pos caller split.bb_label ret i (lbl,lo))
    (inl_restore_caller_pos caller split.bb_label ret i (dst,k))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all inl_restore_jump_cfg >> strip_tac >>
  `k = 0 /\ lo < LENGTH bb.bb_instructions` by fs[inl_restore_unwritten_jump_def] >>
  `ALL_DISTINCT (fn_labels caller) /\ fn_succs_closed caller /\ EVERY bb_well_formed caller.fn_blocks` by
    (fs[wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  `lookup_block split.bb_label caller.fn_blocks = SOME split` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def] >>
  `MEM split.bb_label (fn_labels caller)` by metis_tac[inline_da_block_label] >>
  `fn_cfg_edge out lbl dst` by simp[] >>
  qpat_x_assum `inline_cfg_edges _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [inline_cfg_edges_def]) >>
  disch_then (qspecl_then [`lbl`,`dst`] mp_tac) >>
  simp[] >> strip_tac
  >- (gvs[inline_cfg_namespace_def, inl_restore_caller_pos_def, inline_da_caller_layout_def] >>
      `bb = pre` by metis_tac[inl_restore_lookup_unique] >>
      `LENGTH pre.bb_instructions = i+1` by
        (qpat_assum `MAP _ pre.bb_instructions = _`
          (mp_tac o AP_TERM (Term `LENGTH : string list list -> num`)) >>
         simp[LENGTH_TAKE_EQ, MIN_DEF]) >>
      `lo <= i /\ i < LENGTH split.bb_instructions` by (fs[] >> decide_tac) >>
      `inl_restore_unwritten_interval pre v lo i` by
        (fs[inl_restore_unwritten_interval_def] >> rpt strip_tac >> res_tac) >>
      `inl_restore_unwritten_interval split v lo i` by
        (mp_tac (Q.INST [`tb` |-> `pre:basic_block`, `bb` |-> `split:basic_block`,
          `hi` |-> `i:num`, `extra` |-> `[]:string list`] inl_restore_unwritten_interval_prefix) >> simp[]) >>
      `split.bb_label <> cont.bb_label /\ bb_well_formed split` by (fs[EVERY_MEM] >> metis_tac[]) >>
      simp[] >> metis_tac[inl_restore_unwritten_interval_path])
  >- (`MEM dst (fn_labels caller)` by metis_tac[inline_cfg_edge_labels] >>
      `ret NOTIN set (fn_labels caller)` by fs[inline_cfg_namespace_def] >>
      `bb = cont` by
        (fs[inline_da_caller_layout_def] >>
         metis_tac[inl_restore_lookup_unique]) >>
      `inl_restore_unwritten_interval split v (SUC i + lo) (LENGTH split.bb_instructions)` by
        (mp_tac (Q.INST [`off` |-> `SUC i`, `hi` |-> `LENGTH cont.bb_instructions`,
           `tb` |-> `cont:basic_block`, `bb` |-> `split:basic_block`] inl_restore_unwritten_interval_view_suffix) >>
         `SUC i <= LENGTH split.bb_instructions` by decide_tac >>
         `LENGTH cont.bb_instructions = LENGTH split.bb_instructions - SUC i` by
           fs[inline_da_caller_view_def, LENGTH_DROP] >>
         `SUC i + (LENGTH split.bb_instructions - SUC i) = LENGTH split.bb_instructions` by decide_tac >>
         fs[]) >>
      `bb_well_formed split /\ extend_window_targets (LAST split.bb_instructions) =
        get_successors (LAST split.bb_instructions)` by fs[EVERY_MEM] >>
      `SUC i + lo < LENGTH split.bb_instructions` by
        (fs[inline_da_caller_view_def, LENGTH_DROP] >> decide_tac) >>
      `dst <> ret` by metis_tac[] >>
      simp[inl_restore_caller_pos_def] >>
      ONCE_REWRITE_TAC [ADD_COMM] >>
      metis_tac[inl_restore_caller_cfg_interval_jump, inl_restore_unwritten_jump_path])
  >- (`MEM lbl (fn_labels caller) /\ MEM dst (fn_labels caller)` by
        metis_tac[inline_cfg_edge_labels] >>
      `lbl <> ret /\ dst <> ret` by (fs[inline_cfg_namespace_def] >> metis_tac[]) >>
      `?src. lookup_block lbl caller.fn_blocks = SOME src /\
        MEM src caller.fn_blocks /\ src <> split` by
        (fs[fn_labels_def, MEM_MAP] >>
         metis_tac[venomExecProofsTheory.MEM_lookup_block]) >>
      `inline_da_caller_view bb src.bb_instructions` by
        (first_x_assum drule_all >> strip_tac >>
         `tb = bb` by metis_tac[inl_restore_lookup_unique, venomExecProofsTheory.lookup_block_label] >>
         gvs[]) >>
      `inl_restore_unwritten_interval src v lo (LENGTH src.bb_instructions) /\
        lo < LENGTH src.bb_instructions` by
        (mp_tac (Q.INST [`off` |-> `0`, `tb` |-> `bb:basic_block`,
           `bb` |-> `src:basic_block`, `hi` |-> `LENGTH bb.bb_instructions`]
             inl_restore_unwritten_interval_view_suffix) >>
         `LENGTH bb.bb_instructions = LENGTH src.bb_instructions` by fs[inline_da_caller_view_def] >>
         fs[]) >>
      `bb_well_formed src /\ extend_window_targets (LAST src.bb_instructions) =
        get_successors (LAST src.bb_instructions)` by fs[EVERY_MEM] >>
      simp[inl_restore_caller_pos_def] >>
      metis_tac[inl_restore_caller_cfg_interval_jump, inl_restore_unwritten_jump_path]) >>
  `~MEM lbl (fn_labels caller) /\ lbl <> ret /\ lo = 0` by
    (fs[inline_cfg_namespace_def] >> metis_tac[]) >>
  Cases_on `?cb. lookup_block l callee.fn_blocks = SOME cb /\ inline_cfg_returns cb`
  >- (`dst = ret` by fs[] >>
      `~MEM v (EL i split.bb_instructions).inst_outputs` by metis_tac[] >>
      `inl_restore_unwritten_edge caller v (split.bb_label,i) (split.bb_label,SUC i)` by
        (`i < LENGTH split.bb_instructions` by decide_tac >>
         simp[inl_restore_unwritten_edge_def, get_instruction_def, is_terminator_def]) >>
      simp[inl_restore_caller_pos_def] >> metis_tac[RTC_SINGLE]) >>
  `?d. fn_cfg_edge callee l d /\ dst = STRCAT p d` by (fs[] >> metis_tac[]) >>
  `MEM d (fn_labels callee)` by
    metis_tac[inline_cfg_edge_labels, inline_cfg_namespace_def] >>
  fs[inline_cfg_namespace_def, inl_restore_caller_pos_def]
QED


Theorem inl_restore_caller_jumps_projection[local]:
  (!lbl lo dst k. (MEM lbl (fn_labels caller) \/ lbl = ret \/ lo = 0) /\
    inl_restore_unwritten_jump out v (lbl,lo) (dst,k) ==>
    RTC (inl_restore_unwritten_edge caller v)
      (inl_restore_caller_pos caller cut ret i (lbl,lo))
      (inl_restore_caller_pos caller cut ret i (dst,k))) /\
  (MEM lbl (fn_labels caller) \/ lbl = ret \/ k = 0) /\
  RTC (inl_restore_unwritten_jump out v) (lbl,k) stop ==>
  RTC (inl_restore_unwritten_edge caller v)
    (inl_restore_caller_pos caller cut ret i (lbl,k))
    (inl_restore_caller_pos caller cut ret i stop)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `(!stop. RTC (inl_restore_unwritten_jump out v) (lbl,k) stop ==>
      (MEM (FST stop) (fn_labels caller) \/ FST stop = ret \/ SND stop = 0) /\
      RTC (inl_restore_unwritten_edge caller v)
        (inl_restore_caller_pos caller cut ret i (lbl,k))
        (inl_restore_caller_pos caller cut ret i stop))` suffices_by simp[] >>
  ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> conj_tac >- simp[] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `inl_restore_unwritten_jump out v current next` >>
  PairCases_on `current` >> PairCases_on `next` >> fs[] >>
  `next1 = 0` by fs[inl_restore_unwritten_jump_def] >>
  simp[] >> metis_tac[RTC_TRANSITIVE, transitive_def]
QED

Theorem inl_restore_caller_return_unwritten[local]:
  inline_cfg_namespace caller callee cut ret p entry /\
  inline_cfg_edges caller callee out cut ret p entry
    (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
  wf_function caller /\ MEM cut (fn_labels caller) /\ ALL_DISTINCT (fn_labels out) /\
  (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs ret bb tb) /\
  (!ri. MEM ri (fn_insts callee) /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
    raw_return_user_arity ri = SOME (LENGTH outs) /\ label_positions_ok ri) /\
  lookup_block lbl out.fn_blocks = SOME tb /\
  ~MEM lbl (fn_labels caller) /\ lbl <> ret /\ fn_cfg_edge out lbl ret /\
  inl_restore_unwritten_interval tb v 0 (LENGTH tb.bb_instructions) ==>
  ~MEM v outs
Proof
  strip_tac >>
  `?l bb. MEM l (fn_labels callee) /\ lbl = STRCAT p l /\
    lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb` by
    (qpat_x_assum `inline_cfg_edges _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [inline_cfg_edges_def]) >>
     disch_then (qspecl_then [`lbl`,`ret`] mp_tac) >>
     fs[inline_cfg_namespace_def] >>
     rpt strip_tac >> gvs[AllCaseEqs()] >>
     metis_tac[inline_cfg_edge_labels, wf_function_def]) >>
  `MEM bb callee.fn_blocks /\ bb.bb_label = l` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  `inline_da_clone_layout p (fn_labels callee) args outs ret bb tb` by
    (first_x_assum drule >> strip_tac >>
     `tb' = tb` by metis_tac[inl_restore_lookup_unique, inline_da_clone_layout_def] >>
     gvs[]) >>
  qabbrev_tac `ri = LAST bb.bb_instructions` >>
  `MEM ri bb.bb_instructions /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP)` by
    (fs[inline_cfg_returns_def, Abbr `ri`] >> metis_tac[LAST_MEM]) >>
  `MEM ri (fn_insts callee)` by metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM] >>
  `raw_return_user_arity ri = SOME (LENGTH outs) /\ label_positions_ok ri` by metis_tac[] >>
  `EVERY (\op. ~is_label_op op) ri.inst_operands` by metis_tac[inline_da_clone_return_operands] >>
  CCONTR_TAC >> gvs[] >>
  `inline_da_local tb (LENGTH tb.bb_instructions) v` by metis_tac[inline_da_clone_exit_writes] >>
  fs[inl_restore_unwritten_interval_def, inline_da_local_def] >> metis_tac[]
QED

Theorem inl_restore_caller_nonphi_position[local]:
  wf_function out /\ MEM tb out.fn_blocks /\ k < LENGTH tb.bb_instructions /\
  MEM src caller.fn_blocks /\ j < LENGTH src.bb_instructions /\
  (EL j src.bb_instructions).inst_opcode <> PHI /\
  EL k tb.bb_instructions = EL j src.bb_instructions /\
  i < LENGTH split.bb_instructions /\ (src = split ==> j <> i) /\
  MEM split caller.fn_blocks /\ ALL_DISTINCT (fn_labels caller) /\
  ~MEM ret (fn_labels caller) /\
  MEM pre out.fn_blocks /\ pre.bb_label = split.bb_label /\
  inl_restore_caller_slice pre (TAKE i split.bb_instructions ++ [jump]) /\
  MEM cont out.fn_blocks /\ cont.bb_label = ret /\
  inl_restore_caller_slice cont (DROP (SUC i) split.bb_instructions) /\
  (!bb. MEM bb caller.fn_blocks /\ bb <> split ==>
    ?bb'. MEM bb' out.fn_blocks /\ bb'.bb_label = bb.bb_label /\
          inl_restore_caller_slice bb' bb.bb_instructions) ==>
  (MEM tb.bb_label (fn_labels caller) \/ tb.bb_label = ret) /\
  inl_restore_caller_pos caller split.bb_label ret i (tb.bb_label,k) = (src.bb_label,j)
Proof
  strip_tac >>
  `MEM src.bb_label (fn_labels caller) /\ src.bb_label <> ret` by
    metis_tac[inline_da_block_label] >>
  Cases_on `src = split`
  >- (Cases_on `j < i`
      >- (`LENGTH pre.bb_instructions = i + 1` by
            fs[inl_restore_caller_slice_def, LENGTH_TAKE_EQ, MIN_DEF] >>
          `EL j pre.bb_instructions = EL j src.bb_instructions` by
            (qpat_x_assum `inl_restore_caller_slice pre _`
               (mp_tac o REWRITE_RULE [inl_restore_caller_slice_def]) >>
             simp[LENGTH_TAKE_EQ, MIN_DEF] >>
             disch_then (qspec_then `j` mp_tac) >>
             fs[EL_APPEND1, LENGTH_TAKE_EQ, MIN_DEF, EL_TAKE]) >>
          `j < LENGTH pre.bb_instructions` by decide_tac >>
          `tb = pre /\ k = j` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
          gvs[inl_restore_caller_pos_def]) >>
      `LENGTH cont.bb_instructions = LENGTH src.bb_instructions - SUC i` by
        fs[inl_restore_caller_slice_def, LENGTH_DROP] >>
      `j-i-1 < LENGTH cont.bb_instructions /\ j-i-1 + SUC i = j` by (fs[] >> decide_tac) >>
      `EL (j-i-1) cont.bb_instructions = EL j src.bb_instructions` by
        (qpat_x_assum `inl_restore_caller_slice cont _`
           (mp_tac o REWRITE_RULE [inl_restore_caller_slice_def]) >>
         simp[LENGTH_DROP] >> disch_then (qspec_then `j-i-1` mp_tac) >>
         fs[EL_DROP, ADD_COMM]) >>
      `tb = cont /\ k = j-i-1` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
      gvs[inl_restore_caller_pos_def]) >>
  qpat_x_assum `!bb. MEM bb caller.fn_blocks /\ bb <> split ==> _`
    (qspec_then `src` mp_tac) >> simp[] >> strip_tac >>
  `j < LENGTH bb'.bb_instructions /\ EL j bb'.bb_instructions = EL j src.bb_instructions` by
    fs[inl_restore_caller_slice_def] >>
  `tb = bb' /\ k = j` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
  gvs[inl_restore_caller_pos_def]
QED


Theorem inl_restore_caller_interval_projection[local]:
  wf_function caller /\ ALL_DISTINCT (fn_labels out) /\
  MEM split caller.fn_blocks /\ SUC i < LENGTH split.bb_instructions /\
  ~MEM ret (fn_labels caller) /\
  MEM pre out.fn_blocks /\ pre.bb_label = split.bb_label /\
  inline_da_caller_view pre (TAKE i split.bb_instructions ++ [jump]) /\
  MEM cont out.fn_blocks /\ cont.bb_label = ret /\
  inline_da_caller_view cont (DROP (SUC i) split.bb_instructions) /\
  (!bb. MEM bb caller.fn_blocks /\ bb <> split ==> ?tb.
    MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
    inline_da_caller_view tb bb.bb_instructions) /\
  lookup_block lbl out.fn_blocks = SOME tb /\
  (MEM lbl (fn_labels caller) \/ lbl = ret) /\
  inl_restore_unwritten_interval tb v lo hi /\
  hi < LENGTH tb.bb_instructions /\ (lbl = split.bb_label ==> hi <> i) ==>
  RTC (inl_restore_unwritten_edge caller v)
    (inl_restore_caller_pos caller split.bb_label ret i (lbl,lo))
    (inl_restore_caller_pos caller split.bb_label ret i (lbl,hi))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (fn_labels caller) /\ EVERY bb_well_formed caller.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `lookup_block split.bb_label caller.fn_blocks = SOME split /\ bb_well_formed split` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def, EVERY_MEM] >>
  `MEM split.bb_label (fn_labels caller) /\ split.bb_label <> ret` by metis_tac[inline_da_block_label] >>
  Cases_on `lbl = ret`
  >- (`tb = cont` by metis_tac[inl_restore_lookup_unique] >>
      `inl_restore_unwritten_interval split v (SUC i + lo) (SUC i + hi)` by
        (`SUC i <= LENGTH split.bb_instructions` by decide_tac >>
         metis_tac[inl_restore_unwritten_interval_view_suffix]) >>
      `SUC i + hi < LENGTH split.bb_instructions` by
        (fs[inline_da_caller_view_def, LENGTH_DROP] >> decide_tac) >>
      simp[inl_restore_caller_pos_def] >> ONCE_REWRITE_TAC [ADD_COMM] >>
      metis_tac[inl_restore_unwritten_interval_path]) >>
  Cases_on `lbl = split.bb_label`
  >- (`tb = pre` by metis_tac[inl_restore_lookup_unique] >>
      `LENGTH tb.bb_instructions = i+1` by fs[inline_da_caller_view_def, LENGTH_TAKE_EQ, MIN_DEF] >>
      `hi <= i /\ i < LENGTH split.bb_instructions` by (fs[] >> decide_tac) >>
      `MAP (\x. x.inst_outputs) tb.bb_instructions =
        MAP (\x. x.inst_outputs) (TAKE i split.bb_instructions) ++ [jump.inst_outputs]` by
        fs[inline_da_caller_view_def, MAP_APPEND] >>
      `inl_restore_unwritten_interval split v lo hi` by
        (mp_tac (Q.INST [`bb` |-> `split:basic_block`, `extra` |-> `jump.inst_outputs`]
           inl_restore_unwritten_interval_prefix) >> simp[]) >>
      `hi < LENGTH split.bb_instructions` by decide_tac >>
      simp[inl_restore_caller_pos_def] >> metis_tac[inl_restore_unwritten_interval_path]) >>
  `MEM lbl (fn_labels caller)` by fs[] >>
  `?src. lookup_block lbl caller.fn_blocks = SOME src /\ MEM src caller.fn_blocks /\ src <> split` by
    (fs[fn_labels_def, MEM_MAP] >> metis_tac[venomExecProofsTheory.MEM_lookup_block]) >>
  `inline_da_caller_view tb src.bb_instructions` by
    (first_x_assum drule_all >> strip_tac >>
     `tb' = tb` by metis_tac[inl_restore_lookup_unique, venomExecProofsTheory.lookup_block_label] >>
     gvs[]) >>
  `inl_restore_unwritten_interval src v lo hi` by
    (mp_tac (Q.INST [`off` |-> `0`, `bb` |-> `src:basic_block`] inl_restore_unwritten_interval_view_suffix) >>
     simp[]) >>
  `hi < LENGTH src.bb_instructions` by fs[inline_da_caller_view_def] >>
  simp[inl_restore_caller_pos_def] >> metis_tac[inl_restore_unwritten_interval_path, EVERY_MEM]
QED


Theorem inl_restore_splice_caller_nonphi_position[local]:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  MEM tb out.fn_blocks /\ k < LENGTH tb.bb_instructions /\
  MEM src caller.fn_blocks /\ j < LENGTH src.bb_instructions /\
  (EL j src.bb_instructions).inst_opcode <> PHI /\
  (EL j src.bb_instructions).inst_opcode <> INVOKE /\
  EL k tb.bb_instructions = EL j src.bb_instructions ==>
  (MEM tb.bb_label (fn_labels caller) \/
    tb.bb_label = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter) /\
  inl_restore_caller_pos caller (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter) i (tb.bb_label,k) =
      (src.bb_label,j)
Proof
  strip_tac >> drule_all inl_restore_splice_cfg >> strip_tac >>
  rename1 `find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (jb,ji)` >>
  `jb = b /\ ji = i` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
  qpat_x_assum `jb = b` SUBST_ALL_TAC >> qpat_x_assum `ji = i` SUBST_ALL_TAC >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  qabbrev_tac `split = EL b caller.fn_blocks` >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `ret = return_block_label p ist.is_label_counter` >>
  mp_tac (Q.INST [`p` |-> `p:string`, `ret` |-> `ret:string`,
    `n` |-> `ist.is_next_inst_id`, `split` |-> `split:basic_block`] inl_restore_caller_parts) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `out = fix_inline_phis _ _ _ _` kall_tac >>
  `MEM split caller.fn_blocks` by
    (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  `ALL_DISTINCT (fn_labels caller)` by fs[wf_function_def] >>
  `i < LENGTH split.bb_instructions /\ (src = split ==> j <> i)` by (fs[] >> metis_tac[]) >>
  mp_tac (Q.INST [`pre` |-> `cp':basic_block`] inl_restore_caller_nonphi_position) >> simp[]
QED

Theorem inl_restore_window_member[local]:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (inst = EL r closing.bb_instructions \/ MEM inst (inl_restore_interior opening a mids closing r)) ==>
  MEM inst (fn_insts fn)
Proof
  simp[extend_restore_ok_def, LET_THM, EVERY_MEM, inl_restore_interior_def,
    unitLabelMapIdentityTheory.fn_insts_MEM] >>
  Cases_on `opening = closing` >> simp[MEM_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> metis_tac[EL_MEM, MEM_TAKE, MEM_DROP_IMP]
QED

Theorem inl_restore_splice_caller_redefined:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  extend_restore_ok caller.fn_blocks opening a mids closing r /\
  inl_restore_confined caller opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  inl_restore_redefined_before_use caller closing r (pointer_derived_vars caller {v}) /\
  extend_restore_ok out.fn_blocks topening ta tmids tclosing tr /\
  inl_restore_confined out topening ta tmids tclosing tr /\
  EL ta topening.bb_instructions = EL a opening.bb_instructions /\
  EL tr tclosing.bb_instructions = EL r closing.bb_instructions /\
  inl_restore_interior topening ta tmids tclosing tr =
    inl_restore_interior opening a mids closing r ==>
  inl_restore_redefined_before_use out tclosing tr (pointer_derived_vars out {v})
Proof
  strip_tac >> drule_all inl_restore_splice_cfg >> strip_tac >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  drule_all inl_restore_splice_caller_derived >> strip_tac >>
  `fn_inst_wf caller /\ EVERY inst_shape_ok (fn_insts caller)` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, reachable_ctx_def, MEM_FILTER, EVERY_MEM,
        o1_fn_shape_def, fn_shape_ok_def] >> metis_tac[]) >>
  `EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
       caller.fn_blocks /\
    EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions))
       out.fn_blocks` by metis_tac[inl_restore_window_block_shape] >>
  qabbrev_tac `split = EL b caller.fn_blocks` >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `ret = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `entry = (HD callee.fn_blocks).bb_label` >>
  qabbrev_tac `raw = SND (inline_call_site p ret ist.is_next_inst_id caller callee b i)` >>
  `MEM split caller.fn_blocks /\ SUC i < LENGTH split.bb_instructions` by
    (fs[oEL_THM] >> metis_tac[EL_MEM, ADD1]) >>
  mp_tac (Q.INST [`p` |-> `p:string`, `r` |-> `ret:string`, `ce` |-> `entry:string`,
    `n` |-> `ist.is_next_inst_id`, `split` |-> `split:basic_block`]
    inline_da_layout_indexed) >>
  impl_tac >- simp[Abbr `raw`] >> strip_tac >>
  qpat_x_assum `out = fix_inline_phis _ _ _ _` kall_tac >>
  `ALL_DISTINCT (fn_labels caller) /\ MEM split.bb_label (fn_labels caller)` by
    metis_tac[wf_function_def, inline_da_block_label] >>
  `MEM closing caller.fn_blocks /\ r < LENGTH closing.bb_instructions /\
   (EL r closing.bb_instructions).inst_opcode = SETFMP /\
   MEM tclosing out.fn_blocks /\ tr < LENGTH tclosing.bb_instructions`
    by fs[extend_restore_ok_def, LET_THM] >>
  Q.SUBGOAL_THEN `(MEM tclosing.bb_label (fn_labels caller) \/ tclosing.bb_label = ret) /\
    inl_restore_caller_pos caller split.bb_label ret i (tclosing.bb_label,tr) = (closing.bb_label,r)` (map_every assume_tac o CONJUNCTS)
  >- (mp_tac (Q.INST [`tb` |-> `tclosing:basic_block`, `k` |-> `tr:num`,
       `src` |-> `closing:basic_block`, `j` |-> `r:num`] inl_restore_splice_caller_nonphi_position) >>
      simp[]) >>
  `inl_restore_caller_pos caller split.bb_label ret i (tclosing.bb_label,SUC tr) = (closing.bb_label,SUC r)` by
    (fs[inl_restore_caller_pos_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[] >> decide_tac) >>
  simp[inl_restore_redefined_before_use_def] >> rpt strip_tac >>
  rename1 `w IN pointer_derived_vars out {v}` >>
  `w IN pointer_derived_vars caller {v}` by fs[SUBSET_DEF] >>
  `MEM bb out.fn_blocks /\ k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
   bb.bb_label = lbl` by
    (fs[get_instruction_def, AllCaseEqs()] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label]) >>
  `MEM inst (fn_insts out)` by metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, EL_MEM] >>
  Q.SUBGOAL_THEN `inst = EL r closing.bb_instructions \/
    MEM inst (inl_restore_interior opening a mids closing r)` ASSUME_TAC
  >- (gvs[inl_restore_confined_def] >> metis_tac[]) >>
  `inst.inst_opcode <> PHI /\ inst.inst_opcode <> INVOKE` by
    (qpat_assum `inst = EL r closing.bb_instructions \/ _` DISJ_CASES_TAC
     >- (qpat_x_assum `inst = EL r closing.bb_instructions` SUBST1_TAC >>
         qpat_assum `(EL r closing.bb_instructions).inst_opcode = SETFMP` (fn th => simp[th])) >>
     qpat_assum `extend_restore_ok caller.fn_blocks _ _ _ _ _`
       (mp_tac o SIMP_RULE (srw_ss()) [extend_restore_ok_def, LET_THM, GSYM inl_restore_interior_def, EVERY_MEM]) >>
     metis_tac[]) >>
  `MEM inst (fn_insts caller)` by
    (mp_tac (Q.INST [`fn` |-> `caller:ir_function`] inl_restore_window_member) >> simp[]) >>
  qpat_assum `MEM inst (fn_insts caller)` (strip_assume_tac o MATCH_MP inl_restore_instruction_position) >>
  rename1 `EL j src.bb_instructions = inst` >>
  Q.SUBGOAL_THEN `(MEM lbl (fn_labels caller) \/ lbl = ret) /\
    inl_restore_caller_pos caller split.bb_label ret i (lbl,k) = (src.bb_label,j)` (map_every assume_tac o CONJUNCTS)
  >- (mp_tac (Q.INST [`tb` |-> `bb:basic_block`,
        `src` |-> `src:basic_block`, `j` |-> `j:num`] inl_restore_splice_caller_nonphi_position) >>
      simp[]) >>
  `(lbl = split.bb_label ==> k <> i)` by
    (strip_tac >>
     `split.bb_label <> ret` by metis_tac[] >>
     `src.bb_label = split.bb_label /\ j = k` by
       (qpat_x_assum `inl_restore_caller_pos caller split.bb_label ret i (lbl,k) = _` mp_tac >>
        fs[inl_restore_caller_pos_def] >> metis_tac[]) >>
     `src = split` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
     metis_tac[]) >>
  `!ri. MEM ri (fn_insts callee) /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
    raw_return_user_arity ri = SOME (LENGTH (EL i split.bb_instructions).inst_outputs) /\
    label_positions_ok ri` by
      (mp_tac (Q.INST [`b` |-> `b:num`, `i` |-> `i:num`] inline_da_selected_return_layout) >>
       simp[GSYM markerTheory.Abbrev_def]) >>
  `!l tb. lookup_block l out.fn_blocks = SOME tb /\
    ~MEM l (fn_labels caller) /\ l <> ret /\ fn_cfg_edge out l ret /\
    inl_restore_unwritten_interval tb w 0 (LENGTH tb.bb_instructions) ==>
    ~MEM w (EL i split.bb_instructions).inst_outputs` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`cut` |-> `split.bb_label`, `outs` |-> `(EL i split.bb_instructions).inst_outputs`,
       `args` |-> `rotate_invoke_ops (EL i split.bb_instructions).inst_operands`,
       `v` |-> `w:string`, `lbl` |-> `l:string`] inl_restore_caller_return_unwritten) >> asm_rewrite_tac[]) >>
  `!l lo d idx. (MEM l (fn_labels caller) \/ l = ret \/ lo = 0) /\
    inl_restore_unwritten_jump out w (l,lo) (d,idx) ==>
    RTC (inl_restore_unwritten_edge caller w)
      (inl_restore_caller_pos caller split.bb_label ret i (l,lo))
      (inl_restore_caller_pos caller split.bb_label ret i (d,idx))` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     mp_tac (Q.INST [`lbl` |-> `l:string`, `dst` |-> `d:string`, `k` |-> `idx:num`,
       `pre` |-> `callpre:basic_block`, `v` |-> `w:string`] inl_restore_caller_jump_projection) >>
     asm_rewrite_tac[]) >>
  `EVERY bb_well_formed out.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  Q.SUBGOAL_THEN `?lo. RTC (inl_restore_unwritten_jump out w) (tclosing.bb_label,SUC tr) (lbl,lo) /\
    (lo = k \/ ?src. lookup_block lbl out.fn_blocks = SOME src /\
      inl_restore_unwritten_interval src w lo k)`
    (Q.X_CHOOSE_THEN `lo` (map_every assume_tac o CONJUNCTS))
  >- (drule_all inl_restore_unwritten_path_to_jumps >> simp[]) >>
  `RTC (inl_restore_unwritten_edge caller w) (closing.bb_label,SUC r) (inl_restore_caller_pos caller split.bb_label ret i (lbl,lo))` by
    (mp_tac (Q.INST [`cut` |-> `split.bb_label`, `v` |-> `w:string`,
       `lbl` |-> `tclosing.bb_label`, `k` |-> `SUC tr`, `stop` |-> `(lbl,lo)`]
         inl_restore_caller_jumps_projection) >> asm_rewrite_tac[] >> metis_tac[]) >>
  `inl_restore_unwritten_interval bb w lo k` by
    (Cases_on `lo = k`
     >- fs[inl_restore_unwritten_interval_def] >>
     qpat_x_assum `lo = k \/ _` mp_tac >> simp[]) >>
  `RTC (inl_restore_unwritten_edge caller w) (inl_restore_caller_pos caller split.bb_label ret i (lbl,lo)) (src.bb_label,j)` by
    (qpat_assum `inl_restore_caller_pos caller split.bb_label ret i (lbl,k) = _` (SUBST1_TAC o SYM) >>
     mp_tac (Q.INST [`hi` |-> `k:num`, `pre` |-> `callpre:basic_block`,
       `v` |-> `w:string`, `tb` |-> `bb:basic_block`] inl_restore_caller_interval_projection) >>
     qpat_assum `inline_da_caller_layout out split i callpre cont`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [inline_da_caller_layout_def]) >>
     asm_rewrite_tac[]) >>
  `RTC (inl_restore_unwritten_edge caller w) (closing.bb_label,SUC r) (src.bb_label,j)` by
    metis_tac[RTC_TRANSITIVE, transitive_def] >>
  `lookup_block src.bb_label caller.fn_blocks = SOME src /\ get_instruction src j = SOME inst` by
    (simp[get_instruction_def] >> metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def]) >>
  fs[inl_restore_redefined_before_use_def] >> metis_tac[]
QED


Theorem inl_restore_discipline_inline_one_site:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inl_restore_discipline caller /\ inl_restore_discipline callee /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  inl_restore_discipline out
Proof
  strip_tac >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  `?b i. find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i)` by
    (drule inline_one_site_cases >> metis_tac[]) >>
  simp[inl_restore_discipline_def] >> rpt strip_tac >>
  qabbrev_tac `inst = EL r closing.bb_instructions` >>
  `MEM inst (fn_insts out)` by
    (simp[Abbr `inst`, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  drule_all inl_restore_splice_setfmp_origin >> strip_tac
  >- ( `?sc sr. MEM sc caller.fn_blocks /\ sr < LENGTH sc.bb_instructions /\
         EL sr sc.bb_instructions = inst` by
         metis_tac[inl_restore_instruction_position] >>
       qpat_x_assum `inl_restore_discipline caller` (strip_assume_tac o REWRITE_RULE [inl_restore_discipline_def]) >>
       `?so sa sm v. extend_restore_ok caller.fn_blocks so sa sm sc sr /\
        inl_restore_confined caller so sa sm sc sr /\ (EL sa so.bb_instructions).inst_outputs = [v] /\
        inl_restore_redefined_before_use caller sc sr (pointer_derived_vars caller {v})` by metis_tac[] >>
       drule_all inl_restore_splice_caller_window >> strip_tac >>
       drule_all inl_restore_splice_caller_confined >> strip_tac >>
       drule_all inl_restore_splice_caller_redefined >> strip_tac >>
       `MEM tclosing out.fn_blocks /\ tr < LENGTH tclosing.bb_instructions` by
         fs[extend_restore_ok_def, LET_THM] >>
       `tclosing = closing /\ tr = r` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
       metis_tac[]) >>
  `?sc sr. MEM sc callee.fn_blocks /\ sr < LENGTH sc.bb_instructions /\
      EL sr sc.bb_instructions = src` by
    metis_tac[inl_restore_instruction_position] >>
  qpat_x_assum `inl_restore_discipline callee` (strip_assume_tac o REWRITE_RULE [inl_restore_discipline_def]) >>
  `?so sa sm v. extend_restore_ok callee.fn_blocks so sa sm sc sr /\
    inl_restore_confined callee so sa sm sc sr /\ (EL sa so.bb_instructions).inst_outputs = [v] /\
    inl_restore_redefined_before_use callee sc sr (pointer_derived_vars callee {v})` by metis_tac[] >>
  drule_all inl_restore_nub_window >> strip_tac >>
  `ALL_DISTINCT (MAP (\bb. STRCAT (inline_prefix ist.is_inline_count) bb.bb_label) (nub sm))` by
    (`ALL_DISTINCT (fn_labels callee) /\ EVERY (\bb. MEM bb callee.fn_blocks) (nub sm)` by
       (fs[extend_restore_ok_def, LET_THM] >>
        `o1_fn_shape (reachable_ctx C) callee` by
          (fs[inliner_shape_ok_def, o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
        fs[o1_fn_shape_def, fn_shape_ok_def, wf_function_def]) >>
     irule ALL_DISTINCT_MAP_INJ >> fs[EVERY_MEM, stringTheory.STRCAT_11] >>
     metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block]) >>
  qpat_x_assum `extend_restore_ok callee.fn_blocks so sa sm sc sr` kall_tac >>
  qpat_x_assum `inl_restore_confined callee so sa sm sc sr` kall_tac >>
  drule_all inl_restore_splice_callee_window >> strip_tac >>
  `ALL_DISTINCT tmids` by metis_tac[ALL_DISTINCT_MAP] >>
  `ALL_DISTINCT (nub sm)` by simp[] >>
  drule_all inl_restore_splice_callee_confined >> strip_tac >>
  `(EL ta topening.bb_instructions).inst_outputs =
    [STRCAT (inline_prefix ist.is_inline_count) v]` by
    fs[inline_inst_fields_def, clone_instruction_def] >>
  drule_all inl_restore_splice_callee_redefined >> strip_tac >>
  `inst.inst_operands = (EL tr tclosing.bb_instructions).inst_operands` by fs[inline_inst_fields_def] >>
  `inst = EL tr tclosing.bb_instructions` by metis_tac[inl_restore_unique_confined_restore] >>
  `MEM tclosing out.fn_blocks /\ tr < LENGTH tclosing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  `tclosing = closing /\ tr = r` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
  metis_tac[]
QED

Theorem inl_restore_cfg_region_entry[local]:
  ALL_DISTINCT (fn_labels fn) /\ fn_succs_closed fn /\
  MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids /\
  inl_restore_cfg_region fn.fn_blocks opening mids closing /\
  fn_reachable fn closing.bb_label ==>
  fn_reachable fn opening.bb_label
Proof
  strip_tac >>
  mp_tac inl_restore_cfg_region_by_label >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (fn th => qpat_assum `inl_restore_cfg_region _ _ _ _` (strip_assume_tac o MATCH_MP (iffLR th))) >>
  CCONTR_TAC >>
  `fn_entry_label fn = SOME (HD fn.fn_blocks).bb_label` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def]) >>
  fs[fn_reachable_def] >>
  `!dst. RTC (fn_cfg_edge fn) (HD fn.fn_blocks).bb_label dst ==>
       RTC (fn_cfg_edge fn) (HD fn.fn_blocks).bb_label dst /\
       dst <> closing.bb_label /\ ~MEM dst (MAP (\b. b.bb_label) mids)` by
    (ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> simp[] >>
     rpt strip_tac >> metis_tac[RTC_RULES_RIGHT1]) >>
  metis_tac[]
QED


Theorem inl_restore_interior_filter:
  set (inl_restore_interior opening a (FILTER P mids) closing r) SUBSET
    set (inl_restore_interior opening a mids closing r)
Proof
  Cases_on `opening = closing` >>
  simp[inl_restore_interior_def, SUBSET_DEF, MEM_APPEND, MEM_FLAT, MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

Theorem inl_restore_filtered_use:
  wf_function fn /\ MEM bb (remove_unreachable_blocks fn).fn_blocks /\
  MEM inst bb.bb_instructions /\
  MEM inst (inl_restore_interior opening a mids closing r) /\
  MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\b. MEM b fn.fn_blocks) mids ==>
  MEM inst (inl_restore_interior opening a (FILTER (\b. fn_reachable fn b.bb_label) mids) closing r)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label` by metis_tac[remove_unreachable_blocks_member] >>
  Cases_on `opening = closing` >> simp[inl_restore_interior_def] >>
  fs[inl_restore_interior_def, MEM_APPEND, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  rpt strip_tac >>
  qpat_assum `MEM inst bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `MEM b mids` >>
  qpat_assum `MEM inst b.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  `MEM b fn.fn_blocks` by fs[EVERY_MEM] >>
  `b = bb` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
  metis_tac[]
QED

Theorem inl_restore_remove_unreachable_region[local]:
  wf_function fn /\
  MEM opening fn.fn_blocks /\ MEM closing (remove_unreachable_blocks fn).fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids /\
  inl_restore_cfg_region fn.fn_blocks opening mids closing ==>
  MEM opening (remove_unreachable_blocks fn).fn_blocks /\
  inl_restore_cfg_region (remove_unreachable_blocks fn).fn_blocks
    opening (FILTER (\bb. fn_reachable fn bb.bb_label) mids) closing
Proof
  strip_tac >>
  `MEM closing fn.fn_blocks /\ fn_reachable fn closing.bb_label` by metis_tac[remove_unreachable_blocks_member] >>
  `ALL_DISTINCT (fn_labels fn) /\ fn_succs_closed fn` by fs[wf_function_def] >>
  `fn_reachable fn opening.bb_label` by
    (mp_tac inl_restore_cfg_region_entry >> asm_rewrite_tac[]) >>
  `MEM opening (remove_unreachable_blocks fn).fn_blocks` by metis_tac[remove_unreachable_blocks_member] >>
  simp[] >>
  qabbrev_tac `out = remove_unreachable_blocks fn` >>
  qabbrev_tac `kept = FILTER (\bb. fn_reachable fn bb.bb_label) mids` >>
  `ALL_DISTINCT (fn_labels out)` by metis_tac[remove_unreachable_blocks_wf, wf_function_def] >>
  `EVERY (\bb. MEM bb out.fn_blocks) kept` by
    (fs[Abbr `kept`, Abbr `out`, EVERY_MEM, MEM_FILTER] >>
     metis_tac[remove_unreachable_blocks_member]) >>
  mp_tac (Q.INST [`fn` |-> `out:ir_function`, `mids` |-> `kept:basic_block list`]
    inl_restore_cfg_region_by_label) >> asm_rewrite_tac[] >>
  disch_then (fn th => REWRITE_TAC [th]) >>
  mp_tac inl_restore_cfg_region_by_label >> asm_rewrite_tac[] >> strip_tac >>
  `(HD out.fn_blocks).bb_label = (HD fn.fn_blocks).bb_label` by
    (`fn.fn_blocks <> []` by metis_tac[MEM] >>
     metis_tac[simplifyCfgGraphShapeTheory.remove_unreachable_blocks_head, Abbr `out`]) >>
  `!l. MEM l (MAP (\bb. bb.bb_label) kept) <=>
    MEM l (MAP (\bb. bb.bb_label) mids) /\ fn_reachable fn l` by
    (simp[Abbr `kept`, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (qpat_assum `opening.bb_label NOTIN _` mp_tac >> PURE_REWRITE_TAC [IN_INSERT] >> simp[]) >>
  conj_tac
  >- (qpat_assum `(HD fn.fn_blocks).bb_label NOTIN _` mp_tac >> PURE_REWRITE_TAC [IN_INSERT] >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `fn_cfg_edge fn a d` by
    (qpat_assum `fn_cfg_edge out a d` mp_tac >>
     simp[Abbr `out`, remove_unreachable_blocks_edge_input]) >>
  `fn_reachable fn a /\ fn_reachable fn d` by
    (`?bb. MEM bb out.fn_blocks /\ bb.bb_label = a` by
       (qpat_assum `fn_cfg_edge out a d` (strip_assume_tac o REWRITE_RULE [fn_cfg_edge_def]) >>
        qexists_tac `bb` >> asm_rewrite_tac[]) >>
     `MEM bb (remove_unreachable_blocks fn).fn_blocks` by fs[Abbr `out`] >>
     metis_tac[remove_unreachable_blocks_member, venomExecProofsTheory.fn_reachable_step]) >>
  qpat_x_assum `!a d. fn_cfg_edge fn a d ==> _` (qspecl_then [`a`, `d`] mp_tac) >>
  simp[]
QED

Theorem inl_restore_remove_unreachable_window:
  wf_function fn /\
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions)) fn.fn_blocks /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  MEM closing (remove_unreachable_blocks fn).fn_blocks ==>
  extend_restore_ok (remove_unreachable_blocks fn).fn_blocks
    opening a (FILTER (\bb. fn_reachable fn bb.bb_label) mids) closing r
Proof
  strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
    EVERY (\bb. MEM bb fn.fn_blocks) mids /\
    a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  qabbrev_tac `out = remove_unreachable_blocks fn` >>
  qabbrev_tac `kept = FILTER (\bb. fn_reachable fn bb.bb_label) mids` >>
  `EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions)) out.fn_blocks /\
    EVERY (\bb. MEM bb out.fn_blocks) kept` by
    (fs[Abbr `kept`, Abbr `out`, EVERY_MEM, MEM_FILTER] >>
     metis_tac[remove_unreachable_blocks_member]) >>
  `opening <> closing ==> MEM opening out.fn_blocks /\
    inl_restore_cfg_region out.fn_blocks opening kept closing` by
    (strip_tac >>
     `inl_restore_cfg_region fn.fn_blocks opening mids closing` by
       (mp_tac (Q.INST [`bbs` |-> `fn.fn_blocks`] inl_restore_window_cfg) >>
        asm_rewrite_tac[] >> strip_tac >> metis_tac[]) >>
     fs[Abbr `out`, Abbr `kept`] >> metis_tac[inl_restore_remove_unreachable_region]) >>
  `MEM opening out.fn_blocks` by metis_tac[] >>
  mp_tac (Q.INST [`bbs` |-> `out.fn_blocks`, `mids` |-> `kept:basic_block list`] inl_restore_window_cfg) >>
  impl_tac >- simp[] >>
  disch_then (fn th => REWRITE_TAC [th]) >>
  `?v. (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL a opening.bb_instructions).inst_outputs = [v] /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP /\
    (EL r closing.bb_instructions).inst_operands = [Var v] /\
    EVERY (\i. ~MEM v i.inst_outputs /\ ~MEM i.inst_opcode
        [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
         INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI])
      (inl_restore_interior opening a mids closing r)` by
    (fs[extend_restore_ok_def, LET_THM, GSYM inl_restore_interior_def] >> metis_tac[]) >>
  qexists_tac `v` >> asm_rewrite_tac[] >>
  `set (inl_restore_interior opening a kept closing r) SUBSET
   set (inl_restore_interior opening a mids closing r)` by simp[Abbr `kept`, inl_restore_interior_filter] >>
  conj_tac >- fs[EVERY_MEM, SUBSET_DEF] >>
  Cases_on `opening = closing` >> fs[extend_restore_ok_def, LET_THM, Abbr `kept`]
QED


Theorem inl_restore_pointer_edges_subset[local]:
  (!i x y. MEM i (fn_insts out) /\ is_pointer_preserving_op i.inst_opcode /\
      MEM (Var x) i.inst_operands /\ MEM y i.inst_outputs ==>
    ?j. MEM j (fn_insts fn) /\ is_pointer_preserving_op j.inst_opcode /\
      MEM (Var x) j.inst_operands /\ MEM y j.inst_outputs) ==>
  pointer_derived_vars out {v} SUBSET pointer_derived_vars fn {v}
Proof
  strip_tac >> simp[SUBSET_DEF] >>
  ho_match_mp_tac lowerDloadPtrClosureTheory.pointer_derived_vars_induction >>
  simp[] >> conj_tac
  >- (simp[pointer_derived_vars_def] >>
      mp_tac (Q.INST [`xs` |-> `[v]`] lowerDloadPtrClosureTheory.pointer_use_vars_contains) >>
      simp[SUBSET_DEF]) >>
  rpt strip_tac >> res_tac >>
  metis_tac[lowerDloadPtrClosureTheory.pointer_derived_vars_edge, FINITE_SING]
QED

Theorem inl_restore_remove_unreachable_insts:
  set (fn_insts (remove_unreachable_blocks fn)) SUBSET set (fn_insts fn)
Proof
  Cases_on `fn_entry_label fn` >>
  simp[SUBSET_DEF, fn_insts_def, MEM_fn_insts_blocks_iff, remove_unreachable_blocks_def, MEM_FILTER] >>
  metis_tac[]
QED

Theorem inl_restore_remove_unreachable_derived:
  pointer_derived_vars (remove_unreachable_blocks fn) {v} SUBSET pointer_derived_vars fn {v}
Proof
  irule inl_restore_pointer_edges_subset >>
  metis_tac[inl_restore_remove_unreachable_insts, SUBSET_DEF, MEM]
QED

Theorem inl_restore_remove_unreachable_redefined:
  ALL_DISTINCT (fn_labels fn) /\
  inl_restore_redefined_before_use fn closing r roots /\ kept_roots SUBSET roots ==>
  inl_restore_redefined_before_use (remove_unreachable_blocks fn) closing r kept_roots
Proof
  strip_tac >>
  simp[inl_restore_redefined_before_use_def] >> rpt strip_tac >>
  `RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) (lbl,k)` by
    (qpat_x_assum `RTC _ _ _` mp_tac >> match_mp_tac RTC_MONOTONE >>
     PairCases >> simp[inl_restore_unwritten_edge_def, PULL_EXISTS] >>
     metis_tac[simplifyCfgRestrictionTheory.scfg_restriction_lookup_back]) >>
  fs[inl_restore_redefined_before_use_def, SUBSET_DEF] >>
  metis_tac[simplifyCfgRestrictionTheory.scfg_restriction_lookup_back]
QED

Theorem inl_restore_discipline_remove_unreachable:
  wf_function fn /\
  EVERY (\bb. bb_well_formed bb /\
     extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions)) fn.fn_blocks /\
  inl_restore_discipline fn ==>
  inl_restore_discipline (remove_unreachable_blocks fn)
Proof
  strip_tac >> simp[inl_restore_discipline_def] >> rpt strip_tac >>
  `MEM closing fn.fn_blocks` by metis_tac[remove_unreachable_blocks_member] >>
  qpat_x_assum `inl_restore_discipline fn` (strip_assume_tac o REWRITE_RULE [inl_restore_discipline_def]) >>
  first_x_assum (qspecl_then [`closing`, `r`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `extend_restore_ok fn.fn_blocks opening a mids closing r` >>
  qexistsl_tac [`opening`, `a`, `FILTER (\bb. fn_reachable fn bb.bb_label) mids`, `v`] >>
  `pointer_derived_vars (remove_unreachable_blocks fn) {v} SUBSET pointer_derived_vars fn {v}` by
    (irule inl_restore_pointer_edges_subset >>
     mp_tac (Q.INST [`fn` |-> `fn:ir_function`] inl_restore_remove_unreachable_insts) >>
     simp[SUBSET_DEF] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- metis_tac[inl_restore_remove_unreachable_window] >>
  conj_tac
  >- (qpat_x_assum `inl_restore_confined fn _ _ _ _ _` mp_tac >>
      simp[inl_restore_confined_def, fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
      rpt strip_tac >>
      `MEM bb fn.fn_blocks` by metis_tac[remove_unreachable_blocks_member] >>
      `w IN pointer_derived_vars fn {v}` by fs[SUBSET_DEF] >>
      `i = EL r closing.bb_instructions \/
        MEM i (inl_restore_interior opening a mids closing r)` by metis_tac[] >>
      fs[extend_restore_ok_def, LET_THM] >> metis_tac[inl_restore_filtered_use]) >>
  metis_tac[inl_restore_remove_unreachable_redefined, wf_function_def]
QED

Theorem inl_restore_scfg_block_shape[local]:
  scfg_static f ==>
  EVERY (\bb. bb_well_formed bb /\
    extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions)) f.fn_blocks
Proof
  strip_tac >> simp[EVERY_MEM] >> rpt strip_tac
  >- metis_tac[scfg_static_wf, venomExecProofsTheory.wf_function_bb_well_formed] >>
  irule inl_restore_targets_label_positions >>
  `bb_well_formed bb` by metis_tac[scfg_static_wf, venomExecProofsTheory.wf_function_bb_well_formed] >>
  `MEM (LAST bb.bb_instructions) bb.bb_instructions` by
    metis_tac[bb_well_formed_def, LAST_MEM] >>
  `MEM (LAST bb.bb_instructions) (fn_insts f)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  fs[scfg_static_def, fn_inst_wf_def, scfg_shape_def, scfg_inst_shape_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem inl_restore_bypass_label_region[local]:
  scfg_bypass_hyp fn a b out /\ open_label <> b.bb_label /\ close_label <> b.bb_label /\
  (!x y. fn_cfg_edge fn x y ==> (y IN close_label INSERT mid_labels <=> x = open_label \/ x IN mid_labels)) ==>
  !x y. fn_cfg_edge out x y ==>
    (y IN close_label INSERT (mid_labels DELETE b.bb_label) <=>
     x = open_label \/ x IN mid_labels DELETE b.bb_label)
Proof
  strip_tac >>
  drule scfg_bypass_edge_eq >> strip_tac >>
  `fn_cfg_edge fn a.bb_label b.bb_label` by
    (fs[scfg_bypass_hyp_def, can_bypass_jump_def, fn_cfg_edge_def] >>
     qexists_tac `a` >> simp[] >> metis_tac[lookup_block_member_label]) >>
  `fn_cfg_edge fn b.bb_label target` by
    (fs[scfg_bypass_hyp_def, fn_cfg_edge_def] >>
     qexists_tac `b` >> simp[] >> metis_tac[lookup_block_member_label]) >>
  rpt gen_tac >> strip_tac >>
  `x <> b.bb_label /\ y <> b.bb_label /\
    (fn_cfg_edge fn x y \/ x = a.bb_label /\ y = target)` by metis_tac[] >>
  qpat_x_assum `!x y. fn_cfg_edge out x y <=> _` kall_tac >>
  simp[] >> Cases_on `fn_cfg_edge fn x y`
  >- (qpat_x_assum `!x y. fn_cfg_edge fn x y ==> _` (qspecl_then [`x`, `y`] mp_tac) >>
      simp[]) >>
  `x = a.bb_label /\ y = target` by metis_tac[] >>
  qpat_x_assum `!x y. fn_cfg_edge fn x y ==> _`
    (fn th => mp_tac (Q.SPECL [`a.bb_label`, `b.bb_label`] th) >>
              mp_tac (Q.SPECL [`b.bb_label`, `target`] th)) >>
  fs[]
QED

Theorem inl_restore_bypass_lookup_index[local]:
  scfg_bypass_hyp fn a b out /\ lookup_block l out.fn_blocks = SOME bb /\
  get_instruction bb k = SOME i ==>
  ?src j. l <> b.bb_label /\ lookup_block l fn.fn_blocks = SOME src /\
    get_instruction src k = SOME j /\
    i = scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) l j /\
    i.inst_outputs = j.inst_outputs /\
    is_terminator i.inst_opcode = is_terminator j.inst_opcode
Proof
  strip_tac >> drule scfg_bypass_lookup_eq >>
  disch_then (qspec_then `l` mp_tac) >>
  Cases_on `l = b.bb_label` >> simp[] >>
  Cases_on `lookup_block l fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block l fn.fn_blocks = SOME src` >>
  strip_tac >>
  `src.bb_label = l` by metis_tac[lookup_block_member_label] >>
  fs[scfg_bypass_block_def, get_instruction_def, EL_MAP, AllCaseEqs()] >>
  metis_tac[scfg_bypass_image_fields, scfg_bypass_image_classes]
QED


Theorem inl_restore_term_is_last[local]:
  bb_well_formed bb /\ get_instruction bb k = SOME i /\ is_terminator i.inst_opcode ==>
  k = PRE (LENGTH bb.bb_instructions) /\ i = LAST bb.bb_instructions
Proof
  simp[get_instruction_def, AllCaseEqs(), bb_well_formed_def] >> rpt strip_tac >>
  `k = PRE (LENGTH bb.bb_instructions)` by
    (qpat_assum `!j. j < LENGTH bb.bb_instructions /\ is_terminator _ ==> _`
       (qspec_then `k` mp_tac) >> simp[]) >>
  fs[LAST_EL]
QED

Theorem inl_restore_term_target[local]:
  ALL_DISTINCT (fn_labels fn) /\ lookup_block l fn.fn_blocks = SOME bb /\ bb_well_formed bb /\
  extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions) ==>
  (MEM dst (extend_window_targets (LAST bb.bb_instructions)) <=> fn_cfg_edge fn l dst)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = l` by metis_tac[lookup_block_member_label] >>
  `fn_cfg_edge fn l dst <=> MEM dst (bb_succs bb)` by
    metis_tac[cfgNormSupplySimTheory.fn_cfg_edge_member_label] >>
  Cases_on `bb.bb_instructions` >> fs[bb_well_formed_def, bb_succs_def, MEM_nub]
QED


Theorem inl_restore_static_lookup_shape[local]:
  scfg_static f /\ lookup_block l f.fn_blocks = SOME bb ==>
  ALL_DISTINCT (fn_labels f) /\ bb_well_formed bb /\
  extend_window_targets (LAST bb.bb_instructions) = get_successors (LAST bb.bb_instructions)
Proof
  strip_tac >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `wf_function f` by metis_tac[scfg_static_wf] >>
  drule inl_restore_scfg_block_shape >>
  simp[EVERY_MEM] >> disch_then (qspec_then `bb` mp_tac) >>
  fs[wf_function_def]
QED

Theorem inl_restore_bypass_step[local]:
  scfg_bypass_hyp fn a b out /\ inl_restore_unwritten_edge out v p q ==>
  RTC (inl_restore_unwritten_edge fn v) p q
Proof
  PairCases_on `p` >> simp[inl_restore_unwritten_edge_def, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `lookup_block l out.fn_blocks = SOME bb` >>
  rename1 `get_instruction bb k = SOME i` >>
  `?src j. l <> b.bb_label /\ lookup_block l fn.fn_blocks = SOME src /\
      get_instruction src k = SOME j /\ i.inst_outputs = j.inst_outputs /\
      is_terminator i.inst_opcode = is_terminator j.inst_opcode` by
    metis_tac[inl_restore_bypass_lookup_index] >>
  `scfg_static fn /\ scfg_static out` by
    metis_tac[scfg_bypass_old_static, scfg_bypass_normalized, scfg_normalized_static] >>
  Cases_on `is_terminator i.inst_opcode` >> fs[]
  >- (
    `bb_well_formed bb /\ bb_well_formed src` by metis_tac[inl_restore_static_lookup_shape] >>
    `i = LAST bb.bb_instructions /\ j = LAST src.bb_instructions` by
      metis_tac[inl_restore_term_is_last] >>
    `fn_cfg_edge out l dst` by metis_tac[inl_restore_static_lookup_shape, inl_restore_term_target] >>
    Cases_on `fn_cfg_edge fn l dst`
    >- (irule RTC_SINGLE >> simp[inl_restore_unwritten_edge_def, PULL_EXISTS] >>
        metis_tac[inl_restore_static_lookup_shape, inl_restore_term_target]) >>
    `?target. bb_succs b = [target] /\ l = a.bb_label /\ dst = target` by
      metis_tac[scfg_bypass_edge_eq] >>
    `fn_cfg_edge fn l b.bb_label /\ fn_cfg_edge fn b.bb_label dst /\
       lookup_block b.bb_label fn.fn_blocks = SOME b /\ LENGTH b.bb_instructions = 1` by
      (fs[scfg_bypass_hyp_def, can_bypass_jump_def, fn_cfg_edge_def] >>
       conj_tac >- (qexists_tac `a` >> metis_tac[lookup_block_member_label]) >>
       qexists_tac `b` >> simp[] >> metis_tac[lookup_block_member_label]) >>
    `MEM b fn.fn_blocks` by metis_tac[lookup_block_member_label] >>
    `get_instruction b 0 = SOME (LAST b.bb_instructions) /\ is_terminator (LAST b.bb_instructions).inst_opcode /\
       (LAST b.bb_instructions).inst_outputs = []` by
      (`bb_well_formed b /\ MEM (LAST b.bb_instructions) b.bb_instructions` by
         metis_tac[inl_restore_static_lookup_shape, LAST_MEM, bb_well_formed_def] >>
       conj_tac >- (Cases_on `b.bb_instructions` >> fs[get_instruction_def, LENGTH_EQ_NUM_compute]) >>
       conj_tac >- (qpat_x_assum `bb_well_formed b` (mp_tac o REWRITE_RULE [bb_well_formed_def]) >> simp[]) >>
       irule bypassed_block_no_outputs >>
       metis_tac[scfg_static_wf, scfg_static_inst_wf, scfg_bypass_hyp_def]) >>
    irule RTC_RTC >>
    qexists_tac `(b.bb_label,0)` >> conj_tac >> irule RTC_SINGLE >>
    simp[inl_restore_unwritten_edge_def, PULL_EXISTS]
    >- metis_tac[inl_restore_static_lookup_shape, inl_restore_term_target] >>
    metis_tac[inl_restore_static_lookup_shape, inl_restore_term_target]) >>
  irule RTC_SINGLE >> simp[inl_restore_unwritten_edge_def, PULL_EXISTS]
QED


Theorem inl_extend_window_decode_walk:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  extend_decode_window_ok fn opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  inl_restore_inside opening a mids closing r bb k /\
  k < LENGTH bb.bb_instructions /\
  discarded SUBSET pointer_derived_vars fn {v} ==>
  inl_decode_no_stale_reads discarded (DROP k bb.bb_instructions)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `?lo hi. lo <= k /\ k < hi /\ hi <= LENGTH bb.bb_instructions /\
    (hi < LENGTH bb.bb_instructions ==> ~inl_decode_suffix_opcode (EL hi bb.bb_instructions)) /\
    MEM (bb,lo,hi)
      (if opening = closing then [(opening,SUC a,r)]
       else (opening,SUC a,LENGTH opening.bb_instructions)::
         MAP (\bb. (bb,0,LENGTH bb.bb_instructions)) mids ++ [(closing,0,r)])` by
    (`r < LENGTH closing.bb_instructions /\
      (EL r closing.bb_instructions).inst_opcode = SETFMP` by
        fs[extend_restore_ok_def] >>
     Cases_on `opening = closing`
     >- fs[inl_restore_inside_def, inl_decode_suffix_opcode_def,
           pure_decode_opcode_def, operand_only_opcode_def] >>
     fs[inl_restore_inside_def]
     >- (qpat_x_assum `bb = opening` SUBST_ALL_TAC >>
         qexistsl_tac [`SUC a`, `LENGTH opening.bb_instructions`] >> simp[])
     >- (qexistsl_tac [`0`, `LENGTH bb.bb_instructions`] >> simp[MEM_MAP] >>
         metis_tac[])
     >- (qpat_x_assum `bb = closing` SUBST_ALL_TAC >>
         qexistsl_tac [`0`, `r`] >>
         simp[inl_decode_suffix_opcode_def, pure_decode_opcode_def, operand_only_opcode_def] >>
         decide_tac)) >>
  irule inl_window_cut_walk >>
  qexistsl_tac [`hi`, `lo`, `pointer_derived_vars fn {v}`] >> simp[] >>
  qpat_assum `extend_decode_window_ok _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [extend_decode_window_ok_def]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `v` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  simp_tac bool_ss [LET_THM, EVERY_MEM] >>
  disch_then (qspec_then `(bb,lo,hi)` mp_tac) >>
  impl_tac >- (Cases_on `opening = closing` >> fs[]) >>
  simp[inl_decode_suffix_opcode_def] >>
  disch_then (assume_tac o CONJUNCT1) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!j. lo <= j /\ _ ==> _` (qspec_then `j` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem inl_site_forward_extend_decode_prefix:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  wf_function fn /\ fn_inst_wf fn /\ cut_safe_decode_stop G tn fn s /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline F lo C vs /\
  inl_decode_forward_room sites dyn f a.ia_state /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  extend_restore_ok fn.fn_blocks opening alloc mids closing restore /\
  extend_decode_window_ok fn opening alloc mids closing restore /\
  (EL alloc opening.bb_instructions).inst_outputs = [root] /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  inl_restore_inside opening alloc mids closing restore bb s.vs_inst_idx /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  discarded owner SUBSET pointer_derived_vars fn {root} ==>
  in_decode_abort_prefix a.ia_fn a.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)` by
    metis_tac[inl_extend_window_decode_walk] >>
  mp_tac inl_site_forward_projected_decode_prefix >>
  impl_tac >- (simp[] >> metis_tac[optionTheory.SOME_11]) >>
  simp[]
QED

Theorem inl_reach_extend_decode_cut:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  a.ia_fn = t.rc_fn /\ a.ia_state = t.rc_state /\ inl_reach_active t /\
  inl_reach_frame_ghost sites dyn f t.rc_prov t.rc_taint.t_var /\
  inl_reach_zero_offsets f t.rc_prov t.rc_state /\
  inl_decode_paired_room f t.rc_prov /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline F lo C vs /\
  wf_function fn /\ fn_inst_wf fn /\ cut_safe_decode_stop G tn fn s /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  extend_restore_ok fn.fn_blocks opening alloc mids closing restore /\
  extend_decode_window_ok fn opening alloc mids closing restore /\
  (EL alloc opening.bb_instructions).inst_outputs = [root] /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  inl_restore_inside opening alloc mids closing restore bb s.vs_inst_idx /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  discarded owner SUBSET pointer_derived_vars fn {root} ==>
  cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)` by
    metis_tac[inl_extend_window_decode_walk] >>
  mp_tac inl_reach_projected_decode_cut >>
  impl_tac >- (simp[] >> metis_tac[optionTheory.SOME_11]) >>
  simp[]
QED

Theorem inl_restore_interior_as_positions[local]:
  MEM i (inl_restore_interior opening a mids closing r) <=>
  ?bb k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i /\
    inl_restore_inside opening a mids closing r bb k
Proof
  `!xs n. MEM i (TAKE n xs) <=>
    ?k. k < LENGTH xs /\ EL k xs = i /\ k < n` by
    (gen_tac >> gen_tac >> simp[Once MEM_EL, LENGTH_TAKE_EQ] >>
     `!k. k < (if n <= LENGTH xs then n else LENGTH xs) <=> k < LENGTH xs /\ k < n` by
       (gen_tac >> IF_CASES_TAC >> decide_tac) >>
     metis_tac[EL_TAKE]) >>
  `!xs lo. MEM i (DROP lo xs) <=>
    ?k. k < LENGTH xs /\ EL k xs = i /\ lo <= k` by
    (simp[MEM_DROP] >> rpt gen_tac >> eq_tac >> rpt strip_tac
     >- (qexists_tac `m + lo` >> simp[]) >>
     qexists_tac `k - lo` >>
     `k - lo + lo = k` by decide_tac >> simp[]) >>
  Cases_on `opening = closing` >>
  simp[inl_restore_interior_def, inl_restore_inside_def, MEM_APPEND, MEM_FLAT,
       MEM_MAP, PULL_EXISTS] >>
  eq_tac >> rpt strip_tac
  >- (`k + SUC a < LENGTH closing.bb_instructions` by decide_tac >>
      qexists_tac `k + SUC a` >>
      fs[EL_DROP] >> decide_tac)
  >- (qexists_tac `k - SUC a` >>
      `k - SUC a + SUC a = k` by decide_tac >> simp[EL_DROP] >> decide_tac)
  >- (qexistsl_tac [`opening`, `k`] >> simp[] >> decide_tac)
  >- metis_tac[MEM_EL]
  >- metis_tac[]
  >- (disj1_tac >> disj1_tac >> qexists_tac `k` >> fs[])
  >- metis_tac[MEM_EL]
  >- metis_tac[]
QED

Theorem inl_restore_interior_position[local]:
  wf_function fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\b. MEM b fn.fn_blocks) mids /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions ==>
  (MEM (EL k bb.bb_instructions) (inl_restore_interior opening a mids closing r) <=>
   inl_restore_inside opening a mids closing r bb k)
Proof
  simp[inl_restore_interior_as_positions] >> strip_tac >> eq_tac
  >- (rpt strip_tac >>
      `MEM bb' fn.fn_blocks` by
        (qpat_x_assum `inl_restore_inside _ _ _ _ _ _ _` mp_tac >>
         Cases_on `opening = closing` >> fs[inl_restore_inside_def, EVERY_MEM] >>
         metis_tac[]) >>
      metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def]) >>
  metis_tac[]
QED


Theorem inl_restore_bypass_members[local]:
  scfg_bypass_hyp fn a b out /\ MEM bb fn.fn_blocks /\ bb.bb_label <> b.bb_label ==>
  MEM (scfg_bypass_block a b bb) out.fn_blocks
Proof
  strip_tac >> drule scfg_bypass_mem >> disch_then (fn th => REWRITE_TAC[th]) >>
  qexists_tac `bb` >> simp[]
QED

Theorem inl_restore_bypass_inside[local]:
  wf_function fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids /\
  MEM bb fn.fn_blocks /\ bb.bb_label <> b.bb_label ==>
  (inl_restore_inside (scfg_bypass_block a b opening) j
     (MAP (scfg_bypass_block a b) (FILTER (\bl. bl.bb_label <> b.bb_label) mids))
     (scfg_bypass_block a b closing) r (scfg_bypass_block a b bb) k <=>
   inl_restore_inside opening j mids closing r bb k)
Proof
  strip_tac >>
  `!p q. MEM p fn.fn_blocks /\ MEM q fn.fn_blocks ==>
    (scfg_bypass_block a b p = scfg_bypass_block a b q <=> p = q)` by
    (rpt strip_tac >> eq_tac >> strip_tac >> simp[] >>
     `p.bb_label = q.bb_label` by
       metis_tac[scfg_bypass_block_label] >>
     metis_tac[venomExecProofsTheory.same_label_same_block]) >>
  simp[inl_restore_inside_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  Cases_on `opening = closing` >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem inl_restore_bypass_anchors:
  scfg_bypass_hyp fn a b out /\ MEM bb fn.fn_blocks /\
  k < LENGTH bb.bb_instructions /\
  MEM (EL k bb.bb_instructions).inst_opcode [DALLOCA; SETFMP] ==>
  bb.bb_label <> b.bb_label /\
  EL k (scfg_bypass_block a b bb).bb_instructions = EL k bb.bb_instructions
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by
    metis_tac[scfg_bypass_old_static, scfg_static_wf, wf_function_def] >>
  `~is_terminator (EL k bb.bb_instructions).inst_opcode /\
    (EL k bb.bb_instructions).inst_opcode <> PHI` by fs[is_terminator_def] >>
  conj_tac
  >- (strip_tac >>
      `MEM b fn.fn_blocks /\ LENGTH b.bb_instructions = 1` by
        metis_tac[scfg_bypass_hyp_def, can_bypass_jump_def, lookup_block_member_label] >>
      `wf_function fn` by metis_tac[scfg_bypass_old_static, scfg_static_wf] >>
      `bb = b` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
      `bb_well_formed b` by metis_tac[venomExecProofsTheory.wf_function_bb_well_formed] >>
      `k = 0` by fs[] >>
      Cases_on `b.bb_instructions` >> gvs[bb_well_formed_def, LENGTH_EQ_NUM_compute]) >>
  simp[scfg_bypass_block_def, EL_MAP, scfg_bypass_image_ordinary]
QED

Theorem inl_restore_bypass_region[local]:
  scfg_bypass_hyp fn a b out /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids /\ opening.bb_label <> b.bb_label /\ closing.bb_label <> b.bb_label /\
  inl_restore_cfg_region fn.fn_blocks opening mids closing ==>
  inl_restore_cfg_region out.fn_blocks (scfg_bypass_block a b opening)
      (MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids))
      (scfg_bypass_block a b closing)
Proof
  strip_tac >>
  `wf_function fn /\ ALL_DISTINCT (fn_labels out)` by
    metis_tac[scfg_bypass_old_static, scfg_static_wf, scfg_bypass_labels_distinct_new] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  qabbrev_tac `kept = MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids)` >>
  `EVERY (\bb. MEM bb out.fn_blocks) kept` by
    (fs[Abbr `kept`, EVERY_MAP, EVERY_FILTER, EVERY_MEM] >> metis_tac[inl_restore_bypass_members]) >>
  `MEM (scfg_bypass_block a b opening) out.fn_blocks /\
    MEM (scfg_bypass_block a b closing) out.fn_blocks` by metis_tac[inl_restore_bypass_members] >>
  mp_tac (Q.INST [`fn` |-> `out:ir_function`, `mids` |-> `kept:basic_block list`,
    `opening` |-> `scfg_bypass_block a b opening`, `closing` |-> `scfg_bypass_block a b closing`]
    inl_restore_cfg_region_by_label) >> impl_tac >- simp[] >>
  disch_then (fn th => REWRITE_TAC[th]) >>
  mp_tac inl_restore_cfg_region_by_label >> asm_rewrite_tac[] >> strip_tac >>
  `(HD out.fn_blocks).bb_label = (HD fn.fn_blocks).bb_label` by
    (`fn_entry_label out = fn_entry_label fn` by metis_tac[scfg_bypass_entry_eq] >>
     Cases_on `fn.fn_blocks` >> Cases_on `out.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def]) >>
  `set (MAP (\bb. bb.bb_label) kept) = set (MAP (\bb. bb.bb_label) mids) DELETE b.bb_label` by
    (simp[Abbr `kept`, EXTENSION, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
     metis_tac[]) >>
  rpt conj_tac
  >- (qpat_x_assum `opening.bb_label NOTIN _` mp_tac >> simp[])
  >- (qpat_x_assum `(HD fn.fn_blocks).bb_label NOTIN _` mp_tac >> simp[]) >>
  mp_tac (Q.INST [`open_label` |-> `opening.bb_label`, `close_label` |-> `closing.bb_label`,
    `mid_labels` |-> `set (MAP (\bb. bb.bb_label) mids)`] inl_restore_bypass_label_region) >>
  simp[]
QED


Theorem inl_restore_bypass_window:
  scfg_bypass_hyp fn a b out /\ extend_restore_ok fn.fn_blocks opening j mids closing r ==>
  extend_restore_ok out.fn_blocks (scfg_bypass_block a b opening) j
    (MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids))
    (scfg_bypass_block a b closing) r
Proof
  strip_tac >>
  `scfg_static fn /\ scfg_static out` by
    metis_tac[scfg_bypass_old_static, scfg_bypass_normalized, scfg_normalized_static] >>
  `wf_function fn /\ wf_function out` by metis_tac[scfg_static_wf] >>
  `EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) fn.fn_blocks /\
   EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) out.fn_blocks` by simp[inl_restore_scfg_block_shape] >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\ EVERY (\bb. MEM bb fn.fn_blocks) mids /\
    j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  mp_tac (Q.INST [`bbs` |-> `fn.fn_blocks`, `a` |-> `j:num`] inl_restore_window_cfg) >>
  impl_tac >- simp[] >>
  disch_then (fn th => qpat_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (iffLR th))) >>
  `opening.bb_label <> b.bb_label /\ closing.bb_label <> b.bb_label /\
    EL j (scfg_bypass_block a b opening).bb_instructions = EL j opening.bb_instructions /\
    EL r (scfg_bypass_block a b closing).bb_instructions = EL r closing.bb_instructions` by
    metis_tac[inl_restore_bypass_anchors, MEM] >>
  qabbrev_tac `kept = MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids)` >>
  `EVERY (\bb. MEM bb out.fn_blocks) kept` by
    (fs[Abbr `kept`, EVERY_MAP, EVERY_FILTER, EVERY_MEM] >> metis_tac[inl_restore_bypass_members]) >>
  `MEM (scfg_bypass_block a b opening) out.fn_blocks /\
    MEM (scfg_bypass_block a b closing) out.fn_blocks` by metis_tac[inl_restore_bypass_members] >>
  mp_tac (inl_restore_window_cfg |> Q.INST [`a` |-> `j:num`] |>
    Q.INST [`bbs` |-> `out.fn_blocks`, `mids` |-> `kept:basic_block list`,
      `opening` |-> `scfg_bypass_block a b opening`, `closing` |-> `scfg_bypass_block a b closing`]) >> impl_tac >- simp[] >>
  disch_then (fn th => REWRITE_TAC[th]) >> qexists_tac `v` >> simp[] >>
  conj_tac
  >- (simp[EVERY_MEM, inl_restore_interior_as_positions, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
      `MEM bb out.fn_blocks` by
        (qpat_x_assum `inl_restore_inside _ _ _ _ _ _ _` mp_tac >>
         simp[inl_restore_inside_def] >>
         Cases_on `scfg_bypass_block a b opening = scfg_bypass_block a b closing` >>
         fs[EVERY_MEM] >> metis_tac[]) >>
      drule scfg_bypass_mem >> disch_then (qspec_then `bb` mp_tac) >> simp[] >>
      disch_then (qx_choose_then `src` strip_assume_tac) >>
      `k < LENGTH src.bb_instructions` by fs[] >>
      `inl_restore_inside opening j mids closing r src k` by
        (fs[Abbr `kept`] >> metis_tac[inl_restore_bypass_inside]) >>
      `MEM (EL k src.bb_instructions) (inl_restore_interior opening j mids closing r)` by
        metis_tac[inl_restore_interior_as_positions] >>
      qpat_x_assum `EVERY _ (inl_restore_interior opening j mids closing r)`
        (qspec_then `EL k src.bb_instructions` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
      simp[scfg_bypass_block_def, EL_MAP] >>
      mp_tac (Q.INST [`A` |-> `a.bb_label`, `B` |-> `b.bb_label`,
        `target` |-> `HD (bb_succs b)`, `l` |-> `src.bb_label`,
        `i` |-> `EL k src.bb_instructions`] scfg_bypass_image_opcode) >>
      simp[] >> strip_tac >> strip_tac >> simp[]) >>
  `scfg_bypass_block a b opening = scfg_bypass_block a b closing <=> opening = closing` by
    (eq_tac >> strip_tac >> simp[] >>
     `opening.bb_label = closing.bb_label` by metis_tac[scfg_bypass_block_label] >>
     metis_tac[venomExecProofsTheory.same_label_same_block]) >>
  Cases_on `opening = closing` >> fs[Abbr `kept`] >>
  metis_tac[inl_restore_bypass_region]
QED


Theorem inl_restore_bypass_derived:
  scfg_bypass_hyp fn a b out ==>
  pointer_derived_vars out {v} SUBSET pointer_derived_vars fn {v}
Proof
  strip_tac >> irule inl_restore_pointer_edges_subset >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM inst bb.bb_instructions` >>
  `?k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by metis_tac[MEM_EL] >>
  `ALL_DISTINCT (fn_labels out)` by metis_tac[scfg_bypass_labels_distinct_new] >>
  `lookup_block bb.bb_label out.fn_blocks = SOME bb` by
    metis_tac[fn_labels_def, venomExecProofsTheory.MEM_lookup_block] >>
  `get_instruction bb k = SOME inst` by simp[get_instruction_def] >>
  drule_all inl_restore_bypass_lookup_index >> strip_tac >>
  rename1 `get_instruction src k = SOME old` >>
  `MEM src fn.fn_blocks /\ MEM old src.bb_instructions` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_member_label, EL_MEM]) >>
  qexistsl_tac [`old`, `src`] >> simp[] >> conj_tac
  >- (mp_tac (Q.INST [`A` |-> `a.bb_label`, `B` |-> `b.bb_label`,
        `target` |-> `HD (bb_succs b)`, `l` |-> `bb.bb_label`, `i` |-> `old`]
        scfg_bypass_image_opcode) >>
      strip_tac >> fs[is_pointer_preserving_op_def]) >>
  metis_tac[scfg_bypass_image_var]
QED

Theorem inl_restore_bypass_redefined:
  scfg_bypass_hyp fn a b out /\
  inl_restore_redefined_before_use fn closing r roots /\ kept_roots SUBSET roots ==>
  inl_restore_redefined_before_use out (scfg_bypass_block a b closing) r kept_roots
Proof
  simp[inl_restore_redefined_before_use_def] >> rpt strip_tac >>
  `!p. RTC (inl_restore_unwritten_edge out v) (closing.bb_label,SUC r) p ==>
        RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) p` by
    (ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> simp[] >> rpt strip_tac >>
     metis_tac[inl_restore_bypass_step, RTC_RTC]) >>
  drule_all inl_restore_bypass_lookup_index >> strip_tac >>
  `v IN roots` by fs[SUBSET_DEF] >>
  metis_tac[scfg_bypass_image_var]
QED

Theorem inl_restore_bypass_confined:
  scfg_bypass_hyp fn a b out /\ extend_restore_ok fn.fn_blocks opening j mids closing r /\
  inl_restore_confined fn opening j mids closing r /\
  (EL j opening.bb_instructions).inst_outputs = [v] ==>
  inl_restore_confined out (scfg_bypass_block a b opening) j
    (MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids))
    (scfg_bypass_block a b closing) r
Proof
  strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\ EVERY (\bb. MEM bb fn.fn_blocks) mids /\
    j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
    (EL j opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP` by fs[extend_restore_ok_def, LET_THM] >>
  `EL j (scfg_bypass_block a b opening).bb_instructions = EL j opening.bb_instructions /\
    EL r (scfg_bypass_block a b closing).bb_instructions = EL r closing.bb_instructions` by
    metis_tac[inl_restore_bypass_anchors, MEM] >>
  simp[inl_restore_confined_def, fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM inst bb.bb_instructions` >>
  `?k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by metis_tac[MEM_EL] >>
  `ALL_DISTINCT (fn_labels out)` by metis_tac[scfg_bypass_labels_distinct_new] >>
  `lookup_block bb.bb_label out.fn_blocks = SOME bb` by
    metis_tac[fn_labels_def, venomExecProofsTheory.MEM_lookup_block] >>
  `get_instruction bb k = SOME inst` by simp[get_instruction_def] >>
  drule_all inl_restore_bypass_lookup_index >> strip_tac >>
  rename1 `get_instruction src k = SOME old` >>
  `MEM src fn.fn_blocks /\ k < LENGTH src.bb_instructions /\ EL k src.bb_instructions = old` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_member_label]) >>
  `?src'. MEM src' fn.fn_blocks /\ bb = scfg_bypass_block a b src'` by
    metis_tac[scfg_bypass_mem] >>
  `wf_function fn` by metis_tac[scfg_bypass_old_static, scfg_static_wf] >>
  `src' = src` by
    (`src.bb_label = bb.bb_label /\ src'.bb_label = bb.bb_label` by
       metis_tac[scfg_bypass_block_label, lookup_block_member_label] >>
     metis_tac[venomExecProofsTheory.same_label_same_block]) >>
  `w IN pointer_derived_vars fn {v}` by
    (mp_tac (Q.INST [`v` |-> `v:string`] inl_restore_bypass_derived) >> simp[SUBSET_DEF]) >>
  `MEM (Var w) old.inst_operands` by metis_tac[scfg_bypass_image_var] >>
  `MEM old src.bb_instructions` by metis_tac[EL_MEM] >>
  qpat_x_assum `inl_restore_confined fn _ _ _ _ _` mp_tac >>
  simp[inl_restore_confined_def, fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
  disch_then (qspecl_then [`old`, `w`, `src`] mp_tac) >> simp[EL_MEM] >>
  strip_tac
  >- ( `src = closing /\ k = r` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
       gvs[]) >>
  `inl_restore_inside opening j mids closing r src k` by
    metis_tac[inl_restore_interior_position] >>
  disj2_tac >> simp[inl_restore_interior_as_positions] >>
  qexistsl_tac [`bb`, `k`] >> simp[] >>
  `src.bb_label <> b.bb_label` by metis_tac[lookup_block_member_label] >>
  mp_tac (Q.INST [`bb` |-> `src:basic_block`] inl_restore_bypass_inside) >>
  asm_rewrite_tac[]
QED

Theorem inl_restore_discipline_bypass:
  scfg_bypass_hyp fn a b out /\ inl_restore_discipline fn ==>
  inl_restore_discipline out
Proof
  strip_tac >> simp[inl_restore_discipline_def] >> rpt strip_tac >>
  `?src. MEM src fn.fn_blocks /\ closing = scfg_bypass_block a b src` by metis_tac[scfg_bypass_mem] >>
  `r < LENGTH src.bb_instructions` by fs[] >>
  `EL r closing.bb_instructions = EL r src.bb_instructions` by
    (fs[scfg_bypass_block_def, EL_MAP] >>
     mp_tac (Q.INST [`A` |-> `a.bb_label`, `B` |-> `b.bb_label`,
       `target` |-> `HD (bb_succs b)`, `l` |-> `src.bb_label`, `i` |-> `EL r src.bb_instructions`]
       scfg_bypass_image_opcode) >>
     simp[] >> strip_tac >>
     irule scfg_bypass_image_ordinary >> simp[is_terminator_def]) >>
  `(EL r src.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
  qpat_x_assum `inl_restore_discipline fn` (mp_tac o REWRITE_RULE [inl_restore_discipline_def]) >>
  disch_then (qspecl_then [`src`, `r`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `extend_restore_ok fn.fn_blocks opening j mids src r` >>
  qexistsl_tac [`scfg_bypass_block a b opening`, `j`,
    `MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids)`, `v`] >>
  rpt conj_tac
  >- metis_tac[inl_restore_bypass_window]
  >- metis_tac[inl_restore_bypass_confined]
  >- ( `j < LENGTH opening.bb_instructions /\ MEM opening fn.fn_blocks /\
         (EL j opening.bb_instructions).inst_opcode = DALLOCA` by fs[extend_restore_ok_def, LET_THM] >>
       metis_tac[inl_restore_bypass_anchors, MEM]) >>
  metis_tac[inl_restore_bypass_redefined, inl_restore_bypass_derived]
QED

Theorem inl_restore_no_reach_into_closed_set[local]:
  fn_entry_label fn = SOME e /\ e NOTIN labels /\
  (!x y. fn_cfg_edge fn x y /\ y IN labels ==> x IN labels) ==>
  !l. fn_reachable fn l ==> l NOTIN labels
Proof
  strip_tac >> simp[fn_reachable_def] >>
  ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> simp[] >> metis_tac[]
QED

Theorem inl_restore_chain_edge_ab[local]:
  scfg_chain_hyp fn a b ==> fn_cfg_edge fn a.bb_label b.bb_label
Proof
  simp[scfg_chain_hyp_def, can_merge_blocks_def, fn_cfg_edge_def] >>
  strip_tac >> qexists_tac `a` >> simp[] >> metis_tac[lookup_block_member_label]
QED

Theorem inl_restore_chain_region_boundary[local]:
  scfg_chain_hyp fn a b /\ fn_entry_label fn = SOME e /\
  MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids /\
  opening.bb_label NOTIN closing.bb_label INSERT set (MAP (\bb. bb.bb_label) mids) /\
  closing.bb_label NOTIN set (MAP (\bb. bb.bb_label) mids) /\
  e NOTIN closing.bb_label INSERT set (MAP (\bb. bb.bb_label) mids) /\
  (!x y. fn_cfg_edge fn x y ==>
     (y IN closing.bb_label INSERT set (MAP (\bb. bb.bb_label) mids) <=>
       x = opening.bb_label \/ x IN set (MAP (\bb. bb.bb_label) mids))) ==>
  ~(a = closing /\ b = opening) /\ (a = opening /\ b = closing ==> mids = [])
Proof
  strip_tac >>
  `first_block_no_preds fn /\ ALL_DISTINCT (fn_labels fn)` by
    metis_tac[scfg_chain_hyp_def, scfg_normalized_static, scfg_static_first_no_preds,
              scfg_chain_old_wf, wf_function_def] >>
  `e <> b.bb_label` by
    metis_tac[scfg_chain_hyp_def, simplifyCfgMergeStaticTheory.scfg_merge_not_entry] >>
  conj_tac
  >- (strip_tac >>
      `!l. fn_reachable fn l ==>
           l NOTIN (opening.bb_label INSERT closing.bb_label INSERT set (MAP (\bb. bb.bb_label) mids))` by
        (gen_tac >> strip_tac >> irule inl_restore_no_reach_into_closed_set >> qexists_tac `e` >> simp[] >>
         rpt strip_tac >> gvs[] >> metis_tac[scfg_chain_incoming]) >>
      `fn_reachable fn opening.bb_label` by metis_tac[scfg_chain_hyp_def, scfg_normalized_def] >>
      first_x_assum (qspec_then `opening.bb_label` mp_tac) >> simp[]) >>
  strip_tac >>
  `e NOTIN set (MAP (\bb. bb.bb_label) mids)` by
    (qpat_assum `e NOTIN _` mp_tac >> PURE_REWRITE_TAC [IN_INSERT] >> simp[]) >>
  `!l. fn_reachable fn l ==> l NOTIN set (MAP (\bb. bb.bb_label) mids)` by
    (gen_tac >> strip_tac >> irule inl_restore_no_reach_into_closed_set >> qexists_tac `e` >> simp[] >>
     qexists_tac `fn` >> simp[] >> rpt strip_tac >>
     `x = opening.bb_label \/ x IN set (MAP (\bb. bb.bb_label) mids)` by metis_tac[IN_INSERT] >>
     fs[] >> metis_tac[scfg_chain_old_pred_not_a]) >>
  Cases_on `mids` >> fs[] >>
  `fn_reachable fn h.bb_label` by metis_tac[scfg_chain_hyp_def, scfg_normalized_def] >>
  first_x_assum (qspec_then `h.bb_label` mp_tac) >> simp[]
QED

Theorem inl_restore_chain_region_labels[local]:
  scfg_chain_hyp fn a b /\ open_lbl <> close_lbl /\ open_lbl NOTIN mid_labels /\ close_lbl NOTIN mid_labels /\
  entry_lbl NOTIN close_lbl INSERT mid_labels /\ fn_entry_label fn = SOME entry_lbl /\
  ~(a.bb_label = close_lbl /\ b.bb_label = open_lbl) /\
  (a.bb_label = open_lbl /\ b.bb_label = close_lbl ==> mid_labels = {}) /\
  (!x y. fn_cfg_edge fn x y ==> (y IN close_lbl INSERT mid_labels <=> x = open_lbl \/ x IN mid_labels)) ==>
  inl_restore_chain_label a.bb_label b.bb_label open_lbl <>
    inl_restore_chain_label a.bb_label b.bb_label close_lbl ==>
  !label ms.
    label = inl_restore_chain_label a.bb_label b.bb_label /\
    ms = IMAGE label mid_labels DIFF {label open_lbl; label close_lbl} ==>
    entry_lbl NOTIN label close_lbl INSERT ms /\
    !x y. fn_cfg_edge (scfg_chain fn a b) x y ==>
      (y IN label close_lbl INSERT ms <=> x = label open_lbl \/ x IN ms)
Proof
  CONV_TAC (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) >>
  strip_tac >>
  `a.bb_label <> b.bb_label /\ entry_lbl <> b.bb_label` by
    metis_tac[scfg_chain_hyp_def, scfg_normalized_static, scfg_static_first_no_preds,
              simplifyCfgMergeStaticTheory.scfg_merge_not_entry, scfg_chain_distinct_labels] >>
  `fn_cfg_edge fn a.bb_label b.bb_label` by simp[inl_restore_chain_edge_ab] >>
  `b.bb_label = close_lbl \/ b.bb_label IN mid_labels <=> a.bb_label = open_lbl \/ a.bb_label IN mid_labels` by
    metis_tac[IN_INSERT] >>
  `!x y. fn_cfg_edge (scfg_chain fn a b) x y ==> x <> b.bb_label /\ y <> b.bb_label /\
     (if x = a.bb_label then fn_cfg_edge fn b.bb_label y else fn_cfg_edge fn x y)` by
    (rpt gen_tac >> strip_tac >> qpat_x_assum `fn_cfg_edge (scfg_chain _ _ _) _ _` mp_tac >>
     simp[scfg_chain_edge_eq] >> IF_CASES_TAC >>
     metis_tac[scfg_chain_incoming]) >>
  simp[LET_THM, IN_INSERT, IN_DIFF, IN_IMAGE, PULL_EXISTS] >>
  `!x. x <> b.bb_label ==>
     (x IN IMAGE (inl_restore_chain_label a.bb_label b.bb_label) mid_labels <=>
      x IN mid_labels \/ x = a.bb_label /\ b.bb_label IN mid_labels)` by
    (simp[IN_IMAGE, inl_restore_chain_label_def] >> metis_tac[]) >>
  Cases_on `open_lbl = b.bb_label` >> Cases_on `close_lbl = b.bb_label` >>
  Cases_on `open_lbl = a.bb_label` >> Cases_on `close_lbl = a.bb_label` >>
  fs[inl_restore_chain_label_def] >> rpt strip_tac >>
  gvs[] >> metis_tac[]
QED


Theorem inl_restore_chain_image_member[local]:
  a_lbl <> b_lbl /\ x <> b_lbl ==>
  (x IN IMAGE (inl_restore_chain_label a_lbl b_lbl) labels <=>
   x IN labels \/ x = a_lbl /\ b_lbl IN labels)
Proof
  simp[inl_restore_chain_label_def, IN_IMAGE] >> metis_tac[]
QED

Theorem inl_restore_chain_inside_labels[local]:
  a_lbl <> b_lbl /\ open_lbl NOTIN mid_labels /\ close_lbl NOTIN mid_labels /\
  (open_lbl = close_lbl ==> mid_labels = {} /\ j < r) /\
  (open_lbl <> close_lbl ==>
    ~(a_lbl = close_lbl /\ b_lbl = open_lbl) /\
    (a_lbl = open_lbl /\ b_lbl = close_lbl ==> mid_labels = {}) /\
    (b_lbl = close_lbl \/ b_lbl IN mid_labels <=> a_lbl = open_lbl \/ a_lbl IN mid_labels)) /\
  (open_lbl = a_lbl ==> j < width) /\ (close_lbl = a_lbl ==> r < width) /\
  (src_lbl = a_lbl ==> k < width) ==>
  !new_label new_index open' close' src' mids' j' r' k'.
    new_label = inl_restore_chain_label a_lbl b_lbl /\
    new_index = (\l n. if l = b_lbl then width + n else n) /\
    open' = new_label open_lbl /\ close' = new_label close_lbl /\
    src' = new_label src_lbl /\
    mids' = IMAGE new_label mid_labels DIFF {open';close'} /\
    j' = new_index open_lbl j /\ r' = new_index close_lbl r /\
    k' = new_index src_lbl k ==>
    ((if open' = close' then src' = open' /\ j' < k' /\ k' < r'
      else (src' = open' /\ j' < k') \/ src' IN mids' \/ (src' = close' /\ k' < r')) <=>
     (if open_lbl = close_lbl then src_lbl = open_lbl /\ j < k /\ k < r
      else (src_lbl = open_lbl /\ j < k) \/ src_lbl IN mid_labels \/ (src_lbl = close_lbl /\ k < r)))
Proof
  CONV_TAC (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) >>
  strip_tac >> BETA_TAC >>
  `inl_restore_chain_label a_lbl b_lbl src_lbl <> b_lbl` by
    (simp[inl_restore_chain_label_def] >> IF_CASES_TAC >> simp[]) >>
  asm_simp_tac bool_ss [IN_INSERT, IN_DIFF, inl_restore_chain_image_member] >>
  Cases_on `open_lbl = close_lbl` >>
  Cases_on `open_lbl = b_lbl` >> Cases_on `close_lbl = b_lbl` >>
  Cases_on `open_lbl = a_lbl` >> Cases_on `close_lbl = a_lbl` >>
  Cases_on `src_lbl = b_lbl` >> Cases_on `src_lbl = a_lbl` >>
  Cases_on `a_lbl IN mid_labels` >> Cases_on `b_lbl IN mid_labels` >>
  gvs[inl_restore_chain_label_def] >>
  Cases_on `src_lbl = open_lbl` >> Cases_on `src_lbl = close_lbl` >> gvs[] >>
  decide_tac
QED


Theorem inl_restore_chain_block_label[local,simp]:
  (inl_restore_chain_block a b bb).bb_label =
  inl_restore_chain_label a.bb_label b.bb_label bb.bb_label
Proof
  simp[inl_restore_chain_block_def, inl_restore_chain_label_def] >>
  IF_CASES_TAC >> simp[]
QED

Theorem inl_restore_chain_block_mem[local]:
  scfg_chain_hyp fn a b /\ MEM bb fn.fn_blocks ==>
  MEM (inl_restore_chain_block a b bb) (scfg_chain fn a b).fn_blocks
Proof
  strip_tac >> simp[inl_restore_chain_block_def] >> IF_CASES_TAC >>
  metis_tac[scfg_chain_mem, scfg_chain_hyp_def, lookup_block_member_label,
            scfg_chain_distinct_labels]
QED

Theorem inl_restore_chain_point[local]:
  scfg_chain_hyp fn a b /\ MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  (bb = a ==> k < LENGTH (FRONT a.bb_instructions)) ==>
  inl_restore_chain_index a b bb k < LENGTH (inl_restore_chain_block a b bb).bb_instructions /\
  EL (inl_restore_chain_index a b bb k) (inl_restore_chain_block a b bb).bb_instructions =
    scfg_phi_image a b (inl_restore_chain_block a b bb).bb_label (EL k bb.bb_instructions)
Proof
  strip_tac >>
  `wf_function fn /\ MEM a fn.fn_blocks /\ MEM b fn.fn_blocks /\
   a.bb_label <> b.bb_label` by
    metis_tac[scfg_chain_hyp_def, lookup_block_member_label,
              scfg_chain_old_wf, scfg_chain_distinct_labels] >>
  `bb.bb_label = a.bb_label <=> bb = a` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `bb.bb_label = b.bb_label <=> bb = b` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `a.bb_instructions <> []` by metis_tac[scfg_chain_blocks_nonempty] >>
  Cases_on `bb = b` >> Cases_on `bb = a` >>
  fs[inl_restore_chain_block_def, scfg_chain_block_def, inl_restore_chain_index_def,
     inl_restore_chain_label_def, EL_APPEND_EQN, EL_MAP, EL_FRONT, GSYM NULL_EQ]
QED

Theorem inl_restore_chain_point_origin:
  scfg_chain_hyp fn a b /\ MEM bb (scfg_chain fn a b).fn_blocks /\
  k < LENGTH bb.bb_instructions ==>
  ?src j. MEM src fn.fn_blocks /\ j < LENGTH src.bb_instructions /\
    (src = a ==> j < LENGTH (FRONT a.bb_instructions)) /\
    bb = inl_restore_chain_block a b src /\ k = inl_restore_chain_index a b src j /\
    EL k bb.bb_instructions = scfg_phi_image a b bb.bb_label (EL j src.bb_instructions)
Proof
  strip_tac >>
  `?ob. MEM ob fn.fn_blocks /\ ob.bb_label <> b.bb_label /\ bb = scfg_chain_block a b ob` by
    metis_tac[scfg_chain_mem] >>
  `wf_function fn /\ MEM a fn.fn_blocks /\ MEM b fn.fn_blocks /\
    a.bb_label <> b.bb_label /\ a.bb_instructions <> []` by
    metis_tac[scfg_chain_old_wf, scfg_chain_hyp_def, lookup_block_member_label,
              scfg_chain_distinct_labels, scfg_chain_blocks_nonempty] >>
  `ob.bb_label = a.bb_label <=> ob = a` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `b <> a` by metis_tac[] >>
  Cases_on `ob = a`
  >- (Cases_on `k < LENGTH (FRONT a.bb_instructions)`
      >- (`k < LENGTH a.bb_instructions` by (fs[listTheory.LENGTH_FRONT] >> decide_tac) >>
          qexistsl_tac [`a`, `k`] >>
          fs[scfg_chain_block_def, inl_restore_chain_block_def, inl_restore_chain_index_def,
             EL_MAP, EL_APPEND_EQN, EL_FRONT, GSYM NULL_EQ]) >>
      qexistsl_tac [`b`, `k - LENGTH (FRONT a.bb_instructions)`] >>
      fs[scfg_chain_block_def, inl_restore_chain_block_def, inl_restore_chain_index_def,
         EL_MAP, EL_APPEND_EQN] >>
      decide_tac) >>
  qexistsl_tac [`ob`, `k`] >>
  fs[scfg_chain_block_def, inl_restore_chain_block_def, inl_restore_chain_index_def,
     EL_MAP, EL_APPEND_EQN]
QED


Theorem inl_restore_chain_mid_labels[local]:
  set (MAP (\bb. bb.bb_label) (inl_restore_chain_mids a b opening mids closing)) =
    IMAGE (inl_restore_chain_label a.bb_label b.bb_label) (set (MAP (\bb. bb.bb_label) mids))
     DIFF {(inl_restore_chain_block a b opening).bb_label;
           (inl_restore_chain_block a b closing).bb_label}
Proof
  simp[inl_restore_chain_mids_def, EXTENSION, IN_IMAGE, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED

Theorem inl_restore_chain_window_roles[local]:
  scfg_chain_hyp fn a b /\ extend_restore_ok fn.fn_blocks opening j mids closing r ==>
  opening.bb_label NOTIN set (MAP (\bb. bb.bb_label) mids) /\
  closing.bb_label NOTIN set (MAP (\bb. bb.bb_label) mids) /\
  (opening.bb_label = a.bb_label ==> j < LENGTH (FRONT a.bb_instructions)) /\
  (closing.bb_label = a.bb_label ==> r < LENGTH (FRONT a.bb_instructions)) /\
  (opening.bb_label = closing.bb_label ==> mids = [] /\ j < r) /\
  (opening.bb_label <> closing.bb_label ==>
    (HD fn.fn_blocks).bb_label NOTIN closing.bb_label INSERT set (MAP (\bb. bb.bb_label) mids) /\
    ~(a.bb_label = closing.bb_label /\ b.bb_label = opening.bb_label) /\
    (a.bb_label = opening.bb_label /\ b.bb_label = closing.bb_label ==> mids = []) /\
    (!x y. fn_cfg_edge fn x y ==>
       (y IN closing.bb_label INSERT set (MAP (\bb. bb.bb_label) mids) <=>
        x = opening.bb_label \/ x IN set (MAP (\bb. bb.bb_label) mids))))
Proof
  strip_tac >>
  `wf_function fn /\ MEM a fn.fn_blocks /\ MEM b fn.fn_blocks` by
    metis_tac[scfg_chain_old_wf, scfg_chain_hyp_def, lookup_block_member_label] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\ EVERY (\bb. MEM bb fn.fn_blocks) mids /\
    j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
    (EL j opening.bb_instructions).inst_opcode = DALLOCA /\ (EL r closing.bb_instructions).inst_opcode = SETFMP` by
    fs[extend_restore_ok_def, LET_THM] >>
  `EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) fn.fn_blocks` by
    metis_tac[scfg_chain_hyp_def, scfg_normalized_static, inl_restore_scfg_block_shape] >>
  `opening.bb_label = a.bb_label <=> opening = a` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `closing.bb_label = a.bb_label <=> closing = a` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `opening.bb_label = closing.bb_label <=> opening = closing` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `bb_well_formed a` by metis_tac[venomExecProofsTheory.wf_function_bb_well_formed] >>
  `opening = a ==> j < LENGTH (FRONT a.bb_instructions)` by
    (strip_tac >> irule simplifyCfgChainDataflowTheory.bb_nonterminator_index_front >> fs[is_terminator_def]) >>
  `closing = a ==> r < LENGTH (FRONT a.bb_instructions)` by
    (strip_tac >> irule simplifyCfgChainDataflowTheory.bb_nonterminator_index_front >> fs[is_terminator_def]) >>
  simp[] >> Cases_on `opening = closing` >> fs[]
  >- fs[extend_restore_ok_def, LET_THM] >>
  mp_tac (Q.INST [`bbs` |-> `fn.fn_blocks`, `a` |-> `j:num`] inl_restore_window_cfg) >>
  impl_tac >- simp[] >>
  disch_then (fn th => qpat_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (iffLR th))) >>
  `closing.bb_label NOTIN set (MAP (\bb. bb.bb_label) mids)` by
    (simp[MEM_MAP] >> rpt strip_tac >>
     rename1 `MEM inside_bb mids` >>
     `MEM inside_bb fn.fn_blocks` by fs[EVERY_MEM] >>
     `inside_bb = closing` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
     `MEM (EL r closing.bb_instructions) (inl_restore_interior opening j mids closing r)` by
       (simp[inl_restore_interior_as_positions] >> qexistsl_tac [`closing`, `r`] >>
        fs[inl_restore_inside_def]) >>
     qpat_x_assum `EVERY _ (inl_restore_interior _ _ _ _ _)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `EL r closing.bb_instructions` mp_tac) >> simp[]) >>
  `inl_restore_cfg_region fn.fn_blocks opening mids closing` by
    (qpat_x_assum `if opening = closing then _ else _` mp_tac >> simp[]) >>
  mp_tac inl_restore_cfg_region_by_label >> asm_rewrite_tac[] >> strip_tac >>
  `fn_entry_label fn = SOME (HD fn.fn_blocks).bb_label` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def]) >>
  `~(a = closing /\ b = opening) /\ (a = opening /\ b = closing ==> mids = [])` by
    (mp_tac (Q.INST [`e` |-> `(HD fn.fn_blocks).bb_label`] inl_restore_chain_region_boundary) >>
     asm_rewrite_tac[]) >>
  `opening.bb_label = b.bb_label <=> opening = b` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `closing.bb_label = b.bb_label <=> closing = b` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  fs[IN_INSERT] >> rpt conj_tac
  >- metis_tac[]
  >- metis_tac[] >>
  qpat_assum `!a d. fn_cfg_edge fn a d ==> _` ACCEPT_TAC
QED


Theorem inl_restore_inside_by_label[local]:
  ALL_DISTINCT (fn_labels fn) /\
  MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\b. MEM b fn.fn_blocks) mids /\ MEM bb fn.fn_blocks ==>
  (inl_restore_inside opening j mids closing r bb k <=>
   if opening.bb_label = closing.bb_label then
     bb.bb_label = opening.bb_label /\ j < k /\ k < r
   else (bb.bb_label = opening.bb_label /\ j < k) \/
        bb.bb_label IN set (MAP (\b. b.bb_label) mids) \/
        (bb.bb_label = closing.bb_label /\ k < r))
Proof
  strip_tac >>
  `!p q. MEM p fn.fn_blocks /\ MEM q fn.fn_blocks ==> (p.bb_label = q.bb_label <=> p = q)` by
    metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
  `bb.bb_label IN set (MAP (\b. b.bb_label) mids) <=> MEM bb mids` by
    (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  simp_tac bool_ss [inl_restore_inside_def] >>
  Cases_on `opening = closing` >> fs[] >> metis_tac[]
QED

Theorem inl_restore_chain_mids_members[local]:
  scfg_chain_hyp fn a b /\ EVERY (\bb. MEM bb fn.fn_blocks) mids ==>
  EVERY (\bb. MEM bb (scfg_chain fn a b).fn_blocks)
    (inl_restore_chain_mids a b opening mids closing)
Proof
  simp[inl_restore_chain_mids_def, EVERY_MEM, MEM_FILTER, MEM_MAP, PULL_EXISTS] >>
  metis_tac[inl_restore_chain_block_mem]
QED

Theorem inl_restore_chain_inside[local]:
  scfg_chain_hyp fn a b /\ extend_restore_ok fn.fn_blocks opening j mids closing r /\
  MEM src fn.fn_blocks /\ (src = a ==> k < LENGTH (FRONT a.bb_instructions)) ==>
  (inl_restore_inside (inl_restore_chain_block a b opening) (inl_restore_chain_index a b opening j)
    (inl_restore_chain_mids a b opening mids closing)
    (inl_restore_chain_block a b closing) (inl_restore_chain_index a b closing r)
    (inl_restore_chain_block a b src) (inl_restore_chain_index a b src k) <=>
   inl_restore_inside opening j mids closing r src k)
Proof
  strip_tac >>
  `wf_function fn /\ MEM a fn.fn_blocks` by metis_tac[scfg_chain_old_wf, scfg_chain_hyp_def, lookup_block_member_label] >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels (scfg_chain fn a b))` by
    metis_tac[scfg_chain_labels_distinct, wf_function_def] >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\ EVERY (\bb. MEM bb fn.fn_blocks) mids` by
    fs[extend_restore_ok_def, LET_THM] >>
  drule_all inl_restore_chain_window_roles >> strip_tac >>
  `MEM (inl_restore_chain_block a b opening) (scfg_chain fn a b).fn_blocks /\
    MEM (inl_restore_chain_block a b closing) (scfg_chain fn a b).fn_blocks /\
    MEM (inl_restore_chain_block a b src) (scfg_chain fn a b).fn_blocks /\
    EVERY (\bb. MEM bb (scfg_chain fn a b).fn_blocks) (inl_restore_chain_mids a b opening mids closing)` by
    metis_tac[inl_restore_chain_block_mem, inl_restore_chain_mids_members] >>
  mp_tac (Q.INST [`bb` |-> `src:basic_block`] inl_restore_inside_by_label) >>
  impl_tac >- simp[] >>
  disch_then (fn th => REWRITE_TAC[th]) >>
  mp_tac (inl_restore_inside_by_label |> Q.INST [`fn` |-> `scfg_chain fn a b`,
    `opening` |-> `inl_restore_chain_block a b opening`,
    `closing` |-> `inl_restore_chain_block a b closing`,
    `mids` |-> `inl_restore_chain_mids a b opening mids closing`,
    `j` |-> `inl_restore_chain_index a b opening j`, `r` |-> `inl_restore_chain_index a b closing r`,
    `bb` |-> `inl_restore_chain_block a b src`, `k` |-> `inl_restore_chain_index a b src k`]) >>
  impl_tac >- simp[] >>
  disch_then (fn th => REWRITE_TAC[th]) >>
  `src.bb_label = a.bb_label ==> k < LENGTH (FRONT a.bb_instructions)` by
    metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `a.bb_label <> b.bb_label` by metis_tac[scfg_chain_distinct_labels] >>
  mp_tac (Q.INST [`a_lbl` |-> `a.bb_label`, `b_lbl` |-> `b.bb_label`,
    `open_lbl` |-> `opening.bb_label`, `close_lbl` |-> `closing.bb_label`, `src_lbl` |-> `src.bb_label`,
    `mid_labels` |-> `set (MAP (\bb. bb.bb_label) mids)`, `width` |-> `LENGTH (FRONT a.bb_instructions)`]
    (INST_TYPE [alpha |-> ``:string``]
      (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) inl_restore_chain_inside_labels))) >>
  impl_tac
  >- (simp[] >> strip_tac >>
      qpat_x_assum `opening.bb_label <> closing.bb_label ==> _` mp_tac >>
      simp[IN_INSERT] >> strip_tac >> simp[] >>
      qpat_x_assum `!x y. fn_cfg_edge fn x y ==> _`
        (qspecl_then [`a.bb_label`, `b.bb_label`] mp_tac) >>
      simp[inl_restore_chain_edge_ab]) >>
  simp_tac bool_ss [LET_THM, inl_restore_chain_block_label,
     inl_restore_chain_mid_labels, inl_restore_chain_index_def]
QED


Theorem inl_restore_chain_same_window[local]:
  scfg_chain_hyp fn a b /\ extend_restore_ok fn.fn_blocks opening j mids closing r /\
  inl_restore_chain_block a b opening = inl_restore_chain_block a b closing ==>
  inl_restore_chain_mids a b opening mids closing = [] /\
  inl_restore_chain_index a b opening j < inl_restore_chain_index a b closing r
Proof
  strip_tac >>
  drule_all inl_restore_chain_window_roles >> strip_tac >>
  `(inl_restore_chain_block a b opening).bb_label = (inl_restore_chain_block a b closing).bb_label` by metis_tac[] >>
  qpat_x_assum `(inl_restore_chain_block a b opening).bb_label = _` mp_tac >>
  Cases_on `opening.bb_label = closing.bb_label`
  >- (gvs[inl_restore_chain_index_def, inl_restore_chain_mids_def] >>
      IF_CASES_TAC >> simp[]) >>
  Cases_on `opening.bb_label = b.bb_label` >>
  Cases_on `closing.bb_label = b.bb_label` >>
  gvs[inl_restore_chain_label_def, inl_restore_chain_index_def, inl_restore_chain_mids_def] >>
  strip_tac >> gvs[] >> decide_tac
QED

Theorem inl_restore_chain_cfg_region[local]:
  scfg_chain_hyp fn a b /\ extend_restore_ok fn.fn_blocks opening j mids closing r /\
  inl_restore_chain_block a b opening <> inl_restore_chain_block a b closing ==>
  inl_restore_cfg_region (scfg_chain fn a b).fn_blocks
    (inl_restore_chain_block a b opening) (inl_restore_chain_mids a b opening mids closing)
    (inl_restore_chain_block a b closing)
Proof
  strip_tac >>
  `wf_function fn /\ ALL_DISTINCT (fn_labels (scfg_chain fn a b))` by
    metis_tac[scfg_chain_old_wf, scfg_chain_labels_distinct] >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\ EVERY (\bb. MEM bb fn.fn_blocks) mids` by
    fs[extend_restore_ok_def, LET_THM] >>
  `opening.bb_label <> closing.bb_label` by
    metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `MEM (inl_restore_chain_block a b opening) (scfg_chain fn a b).fn_blocks /\
   MEM (inl_restore_chain_block a b closing) (scfg_chain fn a b).fn_blocks /\
   EVERY (\bb. MEM bb (scfg_chain fn a b).fn_blocks) (inl_restore_chain_mids a b opening mids closing)` by
    metis_tac[inl_restore_chain_block_mem, inl_restore_chain_mids_members] >>
  drule_all inl_restore_chain_window_roles >> strip_tac >>
  `inl_restore_chain_label a.bb_label b.bb_label opening.bb_label <>
      inl_restore_chain_label a.bb_label b.bb_label closing.bb_label` by
    (qpat_x_assum `inl_restore_chain_block a b opening <> _` mp_tac >>
     metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block, inl_restore_chain_block_label]) >>
  `(HD (scfg_chain fn a b).fn_blocks).bb_label = (HD fn.fn_blocks).bb_label` by
    (mp_tac (Q.INST [`f` |-> `fn:ir_function`] scfg_chain_entry_eq) >>
     impl_tac >- simp[] >>
     Cases_on `fn.fn_blocks` >> Cases_on `(scfg_chain fn a b).fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def]) >>
  mp_tac (inl_restore_cfg_region_by_label |> Q.INST
    [`fn` |-> `scfg_chain fn a b`,
     `opening` |-> `inl_restore_chain_block a b opening`,
     `closing` |-> `inl_restore_chain_block a b closing`,
     `mids` |-> `inl_restore_chain_mids a b opening mids closing`]) >>
  impl_tac >- simp[] >>
  disch_then (fn th => REWRITE_TAC[th]) >>
  mp_tac (Q.INST [`open_lbl` |-> `opening.bb_label`, `close_lbl` |-> `closing.bb_label`,
    `mid_labels` |-> `set (MAP (\bb. bb.bb_label) mids)`,
    `entry_lbl` |-> `(HD fn.fn_blocks).bb_label`]
    (CONV_RULE (TOP_DEPTH_CONV Unwind.UNWIND_FORALL_CONV) inl_restore_chain_region_labels)) >>
  impl_tac
  >- (qpat_x_assum `opening.bb_label <> closing.bb_label ==> _` mp_tac >>
      simp[IN_INSERT] >> strip_tac >> simp[] >>
      Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def, wf_function_def]) >>
  asm_simp_tac bool_ss [LET_THM, inl_restore_chain_block_label, inl_restore_chain_mid_labels] >>
  strip_tac >> simp_tac bool_ss [IN_INSERT, IN_DIFF] >> simp[]
QED

Theorem inl_restore_chain_window[local]:
  scfg_chain_hyp fn a b /\ extend_restore_ok fn.fn_blocks opening j mids closing r ==>
  extend_restore_ok (scfg_chain fn a b).fn_blocks
    (inl_restore_chain_block a b opening) (inl_restore_chain_index a b opening j)
    (inl_restore_chain_mids a b opening mids closing)
    (inl_restore_chain_block a b closing) (inl_restore_chain_index a b closing r)
Proof
  strip_tac >>
  `scfg_static fn /\ scfg_static (scfg_chain fn a b)` by
    metis_tac[scfg_chain_hyp_def, scfg_chain_normalized, scfg_normalized_static] >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\ EVERY (\bb. MEM bb fn.fn_blocks) mids /\
    j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  mp_tac (Q.INST [`bbs` |-> `fn.fn_blocks`, `a` |-> `j:num`] inl_restore_window_cfg) >>
  impl_tac >- simp[inl_restore_scfg_block_shape] >>
  disch_then (fn th => qpat_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (iffLR th))) >>
  drule_all inl_restore_chain_window_roles >> strip_tac >>
  `inl_restore_chain_index a b opening j < LENGTH (inl_restore_chain_block a b opening).bb_instructions /\
   inl_restore_chain_index a b closing r < LENGTH (inl_restore_chain_block a b closing).bb_instructions /\
   EL (inl_restore_chain_index a b opening j) (inl_restore_chain_block a b opening).bb_instructions =
     EL j opening.bb_instructions /\
   EL (inl_restore_chain_index a b closing r) (inl_restore_chain_block a b closing).bb_instructions =
     EL r closing.bb_instructions` by
    (`(opening = a ==> j < LENGTH (FRONT a.bb_instructions)) /\
      (closing = a ==> r < LENGTH (FRONT a.bb_instructions))` by metis_tac[] >>
     mp_tac (Q.INST [`bb` |-> `opening:basic_block`, `k` |-> `j:num`] inl_restore_chain_point) >>
     impl_tac >- simp[] >> strip_tac >>
     mp_tac (Q.INST [`bb` |-> `closing:basic_block`, `k` |-> `r:num`] inl_restore_chain_point) >>
     impl_tac >- simp[] >> strip_tac >>
     simp[scfg_phi_image_nonphi]) >>
  `MEM (inl_restore_chain_block a b opening) (scfg_chain fn a b).fn_blocks /\
   MEM (inl_restore_chain_block a b closing) (scfg_chain fn a b).fn_blocks /\
   EVERY (\bb. MEM bb (scfg_chain fn a b).fn_blocks) (inl_restore_chain_mids a b opening mids closing)` by
    metis_tac[inl_restore_chain_block_mem, inl_restore_chain_mids_members] >>
  mp_tac (inl_restore_window_cfg |> Q.INST [`a` |-> `alloc_idx:num`] |> Q.INST
    [`bbs` |-> `(scfg_chain fn a b).fn_blocks`,
     `opening` |-> `inl_restore_chain_block a b opening`, `alloc_idx` |-> `inl_restore_chain_index a b opening j`,
     `closing` |-> `inl_restore_chain_block a b closing`, `r` |-> `inl_restore_chain_index a b closing r`,
     `mids` |-> `inl_restore_chain_mids a b opening mids closing`]) >>
  impl_tac >- simp[inl_restore_scfg_block_shape] >>
  disch_then (fn th => REWRITE_TAC[th]) >> qexists_tac `v` >> simp[] >>
  conj_tac
  >- (simp[EVERY_MEM, inl_restore_interior_as_positions, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
      `MEM bb (scfg_chain fn a b).fn_blocks` by
        (qpat_x_assum `inl_restore_inside _ _ _ _ _ _ _` mp_tac >>
         simp[inl_restore_inside_def] >>
         IF_CASES_TAC >> fs[EVERY_MEM] >> metis_tac[]) >>
      drule_all_then strip_assume_tac inl_restore_chain_point_origin >>
      `inl_restore_inside opening j mids closing r src j'` by
        metis_tac[inl_restore_chain_inside] >>
      `MEM (EL j' src.bb_instructions) (inl_restore_interior opening j mids closing r)` by
        metis_tac[inl_restore_interior_as_positions] >>
      qpat_x_assum `EVERY _ (inl_restore_interior opening j mids closing r)`
        (qspec_then `EL j' src.bb_instructions` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
      simp[]) >>
  IF_CASES_TAC >>
  metis_tac[inl_restore_chain_same_window, inl_restore_chain_cfg_region]
QED

Theorem inl_restore_chain_derived[local]:
  scfg_chain_hyp fn a b ==>
  pointer_derived_vars (scfg_chain fn a b) {v} SUBSET pointer_derived_vars fn {v}
Proof
  strip_tac >> irule inl_restore_pointer_edges_subset >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM inst bb.bb_instructions` >>
  `?k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by metis_tac[MEM_EL] >>
  drule_all_then strip_assume_tac inl_restore_chain_point_origin >>
  qexistsl_tac [`EL j src.bb_instructions`, `src`] >>
  qpat_x_assum `EL k bb.bb_instructions = inst` (assume_tac o SYM) >>
  gvs[EL_MEM, scfg_phi_image_var]
QED

Theorem inl_restore_chain_confined[local]:
  scfg_chain_hyp fn a b /\ extend_restore_ok fn.fn_blocks opening j mids closing r /\
  inl_restore_confined fn opening j mids closing r /\
  (EL j opening.bb_instructions).inst_outputs = [v] ==>
  inl_restore_confined (scfg_chain fn a b)
    (inl_restore_chain_block a b opening) (inl_restore_chain_index a b opening j)
    (inl_restore_chain_mids a b opening mids closing)
    (inl_restore_chain_block a b closing) (inl_restore_chain_index a b closing r)
Proof
  strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
    j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions` by fs[extend_restore_ok_def, LET_THM] >>
  drule_all inl_restore_chain_window_roles >> strip_tac >>
  `(opening = a ==> j < LENGTH (FRONT a.bb_instructions)) /\
      (closing = a ==> r < LENGTH (FRONT a.bb_instructions))` by metis_tac[] >>
  mp_tac (Q.INST [`bb` |-> `opening:basic_block`, `k` |-> `j:num`] inl_restore_chain_point) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (Q.INST [`bb` |-> `closing:basic_block`, `k` |-> `r:num`] inl_restore_chain_point) >>
  impl_tac >- simp[] >> strip_tac >>
  simp[inl_restore_confined_def, fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM inst bb.bb_instructions` >>
  `?k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by metis_tac[MEM_EL] >>
  drule_all_then strip_assume_tac inl_restore_chain_point_origin >>
  rename1 `k = inl_restore_chain_index a b src orig_idx` >>
  `w IN pointer_derived_vars fn {v}` by
    (mp_tac (Q.INST [`v` |-> `v:string`] inl_restore_chain_derived) >> simp[SUBSET_DEF]) >>
  `MEM (Var w) (EL orig_idx src.bb_instructions).inst_operands` by
    metis_tac[scfg_phi_image_var] >>
  qpat_x_assum `inl_restore_confined fn _ _ _ _ _` mp_tac >>
  simp[inl_restore_confined_def, fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
  disch_then (qspecl_then [`EL orig_idx src.bb_instructions`, `w`, `src`] mp_tac) >>
  simp[EL_MEM] >> strip_tac
  >- (`src = closing /\ orig_idx = r` by
        (irule (Q.INST [`bb` |-> `src:basic_block`, `i` |-> `orig_idx:num`,
            `cb` |-> `closing:basic_block`, `j` |-> `r:num`, `fn` |-> `fn:ir_function`]
            fn_inst_ids_distinct_position_unique) >>
         simp[] >> qexists_tac `fn` >> simp[] >>
         metis_tac[scfg_chain_old_wf, wf_function_def]) >>
      gvs[]) >>
  `inl_restore_inside opening j mids closing r src orig_idx` by
    (`wf_function fn /\ EVERY (\bb. MEM bb fn.fn_blocks) mids` by
       metis_tac[scfg_chain_old_wf, extend_restore_ok_def, LET_THM] >>
     mp_tac (Q.INST [`a` |-> `j:num`] inl_restore_interior_position |>
       Q.INST [`bb` |-> `src:basic_block`, `k` |-> `orig_idx:num`]) >> simp[]) >>
  disj2_tac >> simp[inl_restore_interior_as_positions] >>
  qexistsl_tac [`bb`, `k`] >> asm_rewrite_tac[] >>
  conj_tac
  >- metis_tac[] >>
  mp_tac (Q.INST [`k` |-> `orig_idx:num`] inl_restore_chain_inside) >> simp[]
QED

Definition inl_restore_chain_source_pos_def:
  inl_restore_chain_source_pos a b (l,k) =
    if l = a.bb_label /\ LENGTH (FRONT a.bb_instructions) <= k
    then (b.bb_label,k - LENGTH (FRONT a.bb_instructions))
    else (l,k)
End

Theorem inl_restore_chain_source_pos_index[local]:
  scfg_chain_hyp fn a b /\ MEM src fn.fn_blocks /\
  (src = a ==> k < LENGTH (FRONT a.bb_instructions)) ==>
  inl_restore_chain_source_pos a b
    ((inl_restore_chain_block a b src).bb_label,inl_restore_chain_index a b src k) =
    (src.bb_label,k)
Proof
  strip_tac >>
  `wf_function fn /\ MEM a fn.fn_blocks /\ a.bb_label <> b.bb_label` by
    metis_tac[scfg_chain_old_wf, scfg_chain_hyp_def, lookup_block_member_label,
              scfg_chain_distinct_labels] >>
  `src.bb_label = a.bb_label ==> src = a` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  Cases_on `src.bb_label = b.bb_label` >>
  Cases_on `src.bb_label = a.bb_label` >>
  gvs[inl_restore_chain_source_pos_def, inl_restore_chain_label_def, inl_restore_chain_index_def]
QED

Theorem inl_restore_chain_source_pos_join[local]:
  scfg_chain_hyp fn a b ==>
  inl_restore_unwritten_edge fn v (a.bb_label,LENGTH (FRONT a.bb_instructions)) (b.bb_label,0)
Proof
  strip_tac >>
  `lookup_block a.bb_label fn.fn_blocks = SOME a /\ scfg_static fn` by
    metis_tac[scfg_chain_hyp_def, scfg_normalized_static] >>
  drule_all inl_restore_static_lookup_shape >> strip_tac >>
  `a.bb_instructions <> []` by metis_tac[scfg_chain_blocks_nonempty] >>
  `get_instruction a (LENGTH (FRONT a.bb_instructions)) = SOME (LAST a.bb_instructions)` by
    (simp[get_instruction_def, LENGTH_FRONT, EL_PRE_LENGTH, GSYM NULL_EQ] >>
     Cases_on `a.bb_instructions` >> gvs[]) >>
  `is_terminator (LAST a.bb_instructions).inst_opcode` by fs[bb_well_formed_def] >>
  `(LAST a.bb_instructions).inst_outputs = []` by
    (`fn_inst_wf fn` by fs[scfg_static_def] >>
     irule venomExecProofsTheory.terminator_no_outputs >>
     simp[] >>
     fs[fn_inst_wf_def, EVERY_MEM] >>
     first_x_assum irule >> qexists_tac `a` >>
     conj_tac >- metis_tac[lookup_block_member_label] >>
     simp[MEM_EL] >> qexists_tac `LENGTH (FRONT a.bb_instructions)` >>
     fs[get_instruction_def, AllCaseEqs()]) >>
  `MEM b.bb_label (extend_window_targets (LAST a.bb_instructions))` by
    (mp_tac (Q.INST [`l` |-> `a.bb_label`, `bb` |-> `a:basic_block`, `dst` |-> `b.bb_label`]
       inl_restore_term_target) >> simp[inl_restore_chain_edge_ab]) >>
  simp[inl_restore_unwritten_edge_def] >>
  qexistsl_tac [`a`, `LAST a.bb_instructions`] >> simp[]
QED

Theorem inl_restore_chain_source_pos_before_join[local]:
  scfg_chain_hyp fn a b /\ (l = a.bb_label ==> k <= LENGTH (FRONT a.bb_instructions)) ==>
  RTC (inl_restore_unwritten_edge fn v) (l,k) (inl_restore_chain_source_pos a b (l,k))
Proof
  strip_tac >> simp[inl_restore_chain_source_pos_def] >>
  IF_CASES_TAC >> gvs[] >>
  `k = LENGTH (FRONT a.bb_instructions)` by decide_tac >>
  gvs[] >> irule RTC_SINGLE >> simp[inl_restore_chain_source_pos_join]
QED

Theorem inl_restore_chain_lookup_instruction[local]:
  scfg_chain_hyp fn a b /\ lookup_block l (scfg_chain fn a b).fn_blocks = SOME bb /\
  get_instruction bb k = SOME inst ==>
  ?src j. lookup_block src.bb_label fn.fn_blocks = SOME src /\
    j < LENGTH src.bb_instructions /\ (src = a ==> j < LENGTH (FRONT a.bb_instructions)) /\
    bb = inl_restore_chain_block a b src /\ k = inl_restore_chain_index a b src j /\
    l = bb.bb_label /\ inl_restore_chain_source_pos a b (l,k) = (src.bb_label,j) /\
    inst = scfg_phi_image a b l (EL j src.bb_instructions)
Proof
  strip_tac >>
  `l = bb.bb_label /\ MEM bb (scfg_chain fn a b).fn_blocks` by metis_tac[lookup_block_member_label] >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by
    fs[get_instruction_def, AllCaseEqs()] >>
  drule_all_then strip_assume_tac inl_restore_chain_point_origin >>
  qexistsl_tac [`src`, `j`] >> asm_rewrite_tac[] >>
  conj_tac
  >- (`ALL_DISTINCT (fn_labels fn)` by metis_tac[scfg_chain_old_wf, wf_function_def] >>
      metis_tac[fn_labels_def, venomExecProofsTheory.MEM_lookup_block]) >>
  conj_tac
  >- metis_tac[inl_restore_chain_source_pos_index] >>
  metis_tac[]
QED

Theorem inl_restore_chain_fallthrough_pos[local]:
  scfg_chain_hyp fn a b /\ MEM src fn.fn_blocks /\
  (src = a ==> j < LENGTH (FRONT a.bb_instructions)) ==>
  RTC (inl_restore_unwritten_edge fn v) (src.bb_label,SUC j)
    (inl_restore_chain_source_pos a b
      ((inl_restore_chain_block a b src).bb_label,SUC (inl_restore_chain_index a b src j)))
Proof
  strip_tac >>
  `SUC (inl_restore_chain_index a b src j) = inl_restore_chain_index a b src (SUC j)` by
    (simp[inl_restore_chain_index_def] >> IF_CASES_TAC >> simp[]) >>
  Cases_on `src = a`
  >- (`a.bb_label <> b.bb_label` by metis_tac[scfg_chain_distinct_labels] >>
      gvs[inl_restore_chain_label_def, inl_restore_chain_index_def] >>
      irule inl_restore_chain_source_pos_before_join >>
      simp[] >> metis_tac[arithmeticTheory.LESS_EQ]) >>
  `inl_restore_chain_source_pos a b
    ((inl_restore_chain_block a b src).bb_label,inl_restore_chain_index a b src (SUC j)) =
    (src.bb_label,SUC j)` by metis_tac[inl_restore_chain_source_pos_index] >>
  asm_rewrite_tac[] >> simp[]
QED

Theorem inl_restore_chain_step[local]:
  scfg_chain_hyp fn a b /\ inl_restore_unwritten_edge (scfg_chain fn a b) v p q ==>
  RTC (inl_restore_unwritten_edge fn v)
    (inl_restore_chain_source_pos a b p) (inl_restore_chain_source_pos a b q)
Proof
  Cases_on `p` >> rename1 `(l,k)` >>
  simp[inl_restore_unwritten_edge_def] >> rpt strip_tac >>
  drule_all_then strip_assume_tac inl_restore_chain_lookup_instruction >>
  `(EL j src.bb_instructions).inst_outputs = inst.inst_outputs /\
    (EL j src.bb_instructions).inst_opcode = inst.inst_opcode` by
    metis_tac[scfg_phi_image_outputs, scfg_phi_image_opcode] >>
  `get_instruction src j = SOME (EL j src.bb_instructions)` by simp[get_instruction_def] >>
  `~MEM v (EL j src.bb_instructions).inst_outputs` by metis_tac[] >>
  qpat_x_assum `(EL j src.bb_instructions).inst_outputs = inst.inst_outputs` kall_tac >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (qpat_x_assum `if is_terminator inst.inst_opcode then _ else _` mp_tac >>
      asm_simp_tac bool_ss [] >> strip_tac >>
      rename1 `MEM dst (extend_window_targets _)` >>
      `(EL j src.bb_instructions).inst_opcode <> PHI` by metis_tac[is_terminator_def] >>
      `MEM dst (extend_window_targets (EL j src.bb_instructions))` by
        metis_tac[scfg_phi_image_nonphi] >>
      `inl_restore_unwritten_edge fn v (src.bb_label,j) (dst,0)` by
        (PURE_REWRITE_TAC [inl_restore_unwritten_edge_def] >>
         qexistsl_tac [`src`, `EL j src.bb_instructions`] >>
         asm_simp_tac bool_ss [pairTheory.PAIR_EQ] >> metis_tac[]) >>
      PURE_ASM_REWRITE_TAC [] >> irule RTC_RTC >>
      qexists_tac `(dst,0)` >> conj_tac >- metis_tac[RTC_SINGLE] >>
      irule inl_restore_chain_source_pos_before_join >> simp[]) >>
  `~is_terminator (EL j src.bb_instructions).inst_opcode` by metis_tac[] >>
  qpat_x_assum `(EL j src.bb_instructions).inst_opcode = inst.inst_opcode` kall_tac >>
  `inl_restore_unwritten_edge fn v (src.bb_label,j) (src.bb_label,SUC j)` by
    (PURE_REWRITE_TAC [inl_restore_unwritten_edge_def] >>
     qexistsl_tac [`src`, `EL j src.bb_instructions`] >> asm_simp_tac bool_ss []) >>
  qpat_x_assum `if is_terminator inst.inst_opcode then _ else _` mp_tac >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  irule RTC_RTC >> qexists_tac `(src.bb_label,SUC j)` >>
  conj_tac >- metis_tac[RTC_SINGLE] >>
  `MEM src fn.fn_blocks` by metis_tac[lookup_block_member_label] >>
  mp_tac (Q.INST [`v` |-> `v:string`] inl_restore_chain_fallthrough_pos) >>
  impl_tac >- simp[] >>
  disch_then (fn th => ACCEPT_TAC (REWRITE_RULE [] th))
QED

Theorem inl_restore_chain_path[local]:
  scfg_chain_hyp fn a b /\ RTC (inl_restore_unwritten_edge (scfg_chain fn a b) v) p q ==>
  RTC (inl_restore_unwritten_edge fn v)
    (inl_restore_chain_source_pos a b p) (inl_restore_chain_source_pos a b q)
Proof
  strip_tac >>
  pop_assum mp_tac >> qid_spec_tac `q` >>
  ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >>
  simp[] >> rpt strip_tac >> metis_tac[inl_restore_chain_step, RTC_RTC]
QED

Theorem inl_restore_chain_redefined[local]:
  scfg_chain_hyp fn a b /\ MEM closing fn.fn_blocks /\
  (closing = a ==> r < LENGTH (FRONT a.bb_instructions)) /\
  inl_restore_redefined_before_use fn closing r roots /\ kept_roots SUBSET roots ==>
  inl_restore_redefined_before_use (scfg_chain fn a b) (inl_restore_chain_block a b closing)
    (inl_restore_chain_index a b closing r) kept_roots
Proof
  simp[inl_restore_redefined_before_use_def] >> rpt strip_tac >>
  drule_all_then strip_assume_tac inl_restore_chain_lookup_instruction >>
  `RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r)
     (inl_restore_chain_source_pos a b
       ((inl_restore_chain_block a b closing).bb_label,SUC (inl_restore_chain_index a b closing r)))` by
    metis_tac[inl_restore_chain_fallthrough_pos] >>
  `RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) (src.bb_label,j)` by
    (drule_all_then assume_tac inl_restore_chain_path >>
     irule RTC_RTC >>
     qexists_tac `inl_restore_chain_source_pos a b ((inl_restore_chain_block a b closing).bb_label,
       SUC (inl_restore_chain_index a b closing r))` >>
     asm_simp_tac bool_ss [inl_restore_chain_block_label] >>
     metis_tac[inl_restore_chain_block_label]) >>
  `get_instruction src j = SOME (EL j src.bb_instructions)` by simp[get_instruction_def] >>
  `v IN roots` by fs[SUBSET_DEF] >>
  `~MEM (Var v) (EL j src.bb_instructions).inst_operands` by
    (qpat_x_assum `!v lbl k bb inst. _` (qspecl_then [`v`,`src.bb_label`,`j`,`src`,`EL j src.bb_instructions`] mp_tac) >>
     asm_rewrite_tac[]) >>
  metis_tac[scfg_phi_image_var]
QED

val restore_decode_slice = ``
  \P root (at : num -> instruction) lo hi.
    let reads = \j. ?x. x IN P /\ MEM (Var x) (at j).inst_operands in
    (!j. lo <= j /\ j < hi /\ (at j).inst_opcode = ASSERT ==>
      ?b. lo <= b /\ b < j /\ ~inl_decode_suffix_opcode (at b) /\
        !p. b < p /\ p <= j ==> ~reads p) /\
    (!k j. lo <= k /\ k < j /\ j < hi /\
      MEM (at k).inst_opcode [MLOAD; ILOAD; SHA3] /\ reads k /\
      (at j).inst_opcode = ASSERT /\
      (!p. k < p /\ p < j ==> inl_decode_suffix_opcode (at p)) ==>
      ?len other total fits w.
        j = k + 3 /\
        (at k).inst_opcode = MLOAD /\
        (at k).inst_operands = [Var root] /\
        (at k).inst_outputs = [len] /\
        (at (k + 1)).inst_opcode = ADD /\
        (at (k + 1)).inst_operands = [other; Var len] /\
        (at (k + 1)).inst_outputs = [total] /\
        (at (k + 2)).inst_opcode = LT /\
        (at (k + 2)).inst_operands = [Var total; Lit w] /\
        (at (k + 2)).inst_outputs = [fits] /\
        (at j).inst_operands = [Var fits] /\ (at j).inst_outputs = [])
``;

Triviality restore_decode_slice_append:
  lo <= cut /\ cut <= hi /\
  ^restore_decode_slice P root at lo cut /\
  ^restore_decode_slice P root at cut hi ==>
  ^restore_decode_slice P root at lo hi
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >> conj_tac
  >- (rpt strip_tac >> Cases_on `j < cut`
      >- metis_tac[] >>
      `cut <= j` by decide_tac >>
      qpat_assum `!j. cut <= j /\ _ ==> _` (qspec_then `j` mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >> qexists_tac `b` >>
      asm_rewrite_tac[] >> decide_tac) >>
  rpt strip_tac >> Cases_on `j < cut` >- metis_tac[] >>
  Cases_on `cut <= k` >- metis_tac[] >>
  `cut <= j` by decide_tac >>
  qpat_assum `!j. cut <= j /\ _ ==> _` (qspec_then `j` mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `!p. k < p /\ p < j ==> _` (qspec_then `b` mp_tac) >>
  `k < b` by decide_tac >> simp[]
QED

Triviality restore_decode_slice_restrict:
  ^restore_decode_slice P root at lo hi /\ end_idx <= hi ==>
  ^restore_decode_slice P root at lo end_idx
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >> conj_tac >> rpt strip_tac >>
  `j < hi` by decide_tac >> metis_tac[]
QED

Triviality restore_decode_slice_shift:
  ^restore_decode_slice P root (\k. at (k + d)) lo hi <=>
  ^restore_decode_slice P root at (lo + d) (hi + d)
Proof
  simp_tac bool_ss [LET_THM] >> eq_tac >> strip_tac >> conj_tac >> rpt strip_tac
  >- (qpat_assum `!j. _ /\ _ /\ _ ==> ?b. _` (qspec_then `j - d` mp_tac) >>
      `j - d + d = j /\ lo <= j - d /\ j - d < hi` by decide_tac >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      qexists_tac `b + d` >> `lo + d <= b + d /\ b + d < j` by decide_tac >>
      asm_rewrite_tac[] >> rpt strip_tac >>
      `p - d + d = p /\ b < p - d /\ p - d <= j - d` by decide_tac >>
      qpat_assum `!p. b < p /\ p <= j - d ==> _` (qspec_then `p - d` mp_tac) >>
      asm_rewrite_tac[] >> metis_tac[])
  >- (qpat_assum `!k j. _ ==> ?len other total fits w. _`
        (qspecl_then [`k - d`,`j - d`] mp_tac) >>
      `k - d + d = k /\ j - d + d = j /\ lo <= k - d /\ k - d < j - d /\ j - d < hi`
        by decide_tac >>
      impl_tac
      >- (asm_rewrite_tac[] >> conj_tac >- metis_tac[] >> rpt strip_tac >>
          first_x_assum (qspec_then `p + d` mp_tac) >> simp[]) >>
      strip_tac >>
      `k - d + 1 + d = k + 1 /\ k - d + 2 + d = k + 2 /\ j = k + 3` by decide_tac >>
      asm_rewrite_tac[] >> metis_tac[])
  >- (qpat_assum `!j. _ /\ _ /\ _ ==> ?b. _` (qspec_then `j + d` mp_tac) >>
      impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
      qexists_tac `b - d` >> `b - d + d = b /\ lo <= b - d /\ b - d < j` by decide_tac >>
      asm_rewrite_tac[] >> rpt strip_tac >>
      first_x_assum (qspec_then `p + d` mp_tac) >>
      `b < p + d /\ p + d <= j + d` by decide_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  qpat_assum `!k j. _ ==> ?len other total fits w. _` (qspecl_then [`k + d`,`j + d`] mp_tac) >>
  impl_tac
  >- (asm_simp_tac (srw_ss()) [] >> conj_tac >- metis_tac[] >> rpt strip_tac >>
      first_x_assum (qspec_then `p - d` mp_tac) >>
      `p - d + d = p /\ k < p - d /\ p - d < j` by decide_tac >> asm_rewrite_tac[]) >>
  strip_tac >>
  `k + d + 1 = k + 1 + d /\ k + d + 2 = k + 2 + d /\ j = k + 3` by decide_tac >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Triviality restore_decode_slice_image:
  ^restore_decode_slice P root old lo hi /\ Q SUBSET P /\
  (!p. lo <= p /\ p < hi ==>
    (inl_decode_suffix_opcode (new p) <=> inl_decode_suffix_opcode (old p)) /\
    (!x. MEM (Var x) (new p).inst_operands ==> MEM (Var x) (old p).inst_operands) /\
    ((MEM (old p).inst_opcode [MLOAD; ILOAD; SHA3; ADD; LT; ASSERT] \/
      MEM (new p).inst_opcode [MLOAD; ILOAD; SHA3; ADD; LT; ASSERT]) ==> new p = old p)) ==>
  ^restore_decode_slice Q root new lo hi
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  `!p. lo <= p /\ p < hi /\ (new p).inst_opcode = ASSERT ==>
       new p = old p /\ (old p).inst_opcode = ASSERT` by
    (gen_tac >> strip_tac >> qpat_assum `!p. lo <= p /\ p < hi ==> _`
       (qspec_then `p` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     `new p = old p` by (first_assum irule >> simp[]) >> metis_tac[]) >>
  qpat_x_assum `Q SUBSET P` (assume_tac o REWRITE_RULE [SUBSET_DEF]) >> conj_tac
  >- (rpt strip_tac >> `new j = old j /\ (old j).inst_opcode = ASSERT` by metis_tac[] >>
      qpat_assum `!j. lo <= j /\ j < hi /\ _ ==> ?b. _` (qspec_then `j` mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >> qexists_tac `b` >>
      `b < hi` by decide_tac >> asm_rewrite_tac[] >> conj_tac >- metis_tac[] >>
      rpt strip_tac >> `lo <= p /\ p < hi` by decide_tac >> metis_tac[]) >>
  rpt strip_tac >> `lo <= j /\ lo <= k /\ k < hi` by decide_tac >>
  `new j = old j /\ (old j).inst_opcode = ASSERT` by metis_tac[] >>
  `new k = old k` by
    (qpat_assum `!p. lo <= p /\ p < hi ==> _` (qspec_then `k` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     first_assum irule >> RULE_ASSUM_TAC (REWRITE_RULE [MEM]) >> REWRITE_TAC[MEM] >> metis_tac[]) >>
  qpat_assum `!k j. _ ==> ?len other total fits w. _` (qspecl_then [`k`,`j`] mp_tac) >>
  impl_tac
  >- (asm_rewrite_tac[] >> rpt conj_tac
      >- metis_tac[]
      >- metis_tac[] >>
      rpt strip_tac >> `lo <= p /\ p < hi` by decide_tac >> metis_tac[]) >>
  strip_tac >>
  `lo <= k + 1 /\ k + 1 < hi /\ lo <= k + 2 /\ k + 2 < hi` by decide_tac >>
  `new (k + 1) = old (k + 1) /\ new (k + 2) = old (k + 2)` by
    (conj_tac >> qmatch_abbrev_tac `new pos = old pos` >>
     qpat_assum `!p. lo <= p /\ p < hi ==> _` (qspec_then `pos` mp_tac) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     first_assum irule >> disj1_tac >> REWRITE_TAC[MEM] >> metis_tac[]) >>
  qexistsl_tac [`len`,`other`,`total'`,`fits`,`w`] >>
  rpt conj_tac >> metis_tac[]
QED

val restore_decode_slices = ``
  \opening a mids closing r.
    if opening = closing then [(opening,SUC a,r)]
    else (opening,SUC a,LENGTH opening.bb_instructions)::
      MAP (\bb. (bb,0,LENGTH bb.bb_instructions)) mids ++ [(closing,0,r)]
``;

Triviality restore_decode_windows_slices:
  extend_decode_window_ok fn opening a mids closing r <=>
  (extend_restore_ok fn.fn_blocks opening a mids closing r ==>
    !root. (EL a opening.bb_instructions).inst_outputs = [root] ==>
      EVERY (\(bb,lo,hi). ^restore_decode_slice
        (pointer_derived_vars fn {root}) root (\k. EL k bb.bb_instructions) lo hi)
        (^restore_decode_slices opening a mids closing r))
Proof
  simp_tac bool_ss [extend_decode_window_ok_def, inl_decode_suffix_opcode_def, LET_THM]
QED

Theorem restore_decode_slices_prune:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  extend_decode_window_ok fn opening a mids closing r ==>
  extend_decode_window_ok (remove_unreachable_blocks fn) opening a
    (FILTER (\bb. fn_reachable fn bb.bb_label) mids) closing r
Proof
  CONV_TAC (RAND_CONV (REWR_CONV restore_decode_windows_slices)) >>
  simp_tac bool_ss [EVERY_MEM, pairTheory.FORALL_PROD, pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND] >> rpt strip_tac >>
  rename1 `MEM (bb:basic_block,lo,hi) _` >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `pointer_derived_vars fn {root}`,
    `Q` |-> `pointer_derived_vars (remove_unreachable_blocks fn) {root}`,
    `old` |-> `\k. EL k bb.bb_instructions`, `new` |-> `\k. EL k bb.bb_instructions`] restore_decode_slice_image)) >>
  impl_tac >- (simp_tac bool_ss [inl_restore_remove_unreachable_derived] >>
    qpat_assum `extend_decode_window_ok fn _ _ _ _ _`
      (mp_tac o SIMP_RULE bool_ss [restore_decode_windows_slices, EVERY_MEM]) >>
    impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspec_then `root` mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspec_then `(bb,lo,hi)` mp_tac) >>
    simp_tac bool_ss [pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND] >>
    impl_tac >- (Cases_on `opening = closing` >> gvs[MEM_APPEND, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
    BETA_TAC >> simp_tac bool_ss []) >>
  BETA_TAC >> simp_tac bool_ss []
QED

Triviality restore_decode_slice_positions:
  r <= LENGTH closing.bb_instructions /\ ~MEM opening mids /\ ~MEM closing mids ==>
  (MEM (bb,lo,hi) (^restore_decode_slices opening a mids closing r) ==>
    hi <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH bb.bb_instructions ==>
      (inl_restore_inside opening a mids closing r bb k <=> lo <= k /\ k < hi)) /\
  (k < LENGTH bb.bb_instructions /\ inl_restore_inside opening a mids closing r bb k ==>
    ?lo hi. MEM (bb,lo,hi) (^restore_decode_slices opening a mids closing r) /\ lo <= k /\ k < hi)
Proof
  Cases_on `opening = closing` >>
  simp[inl_restore_inside_def, MEM_MAP, MEM_APPEND, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> metis_tac[ZERO_LESS_EQ, LESS_EQ_REFL]
QED

Triviality restore_decode_slice_piece:
  r <= LENGTH closing.bb_instructions /\ ~MEM opening mids /\ ~MEM closing mids /\
  EVERY (\(bb,lo,hi). ^restore_decode_slice P root (\k. EL k bb.bb_instructions) lo hi)
    (^restore_decode_slices opening a mids closing r) /\ Q SUBSET P /\
  hi <= limit /\ limit <= LENGTH src.bb_instructions /\
  (!k. k < limit ==> (inl_restore_inside opening a mids closing r src k <=> lo <= k /\ k < hi)) /\
  (!k. lo <= k /\ k < hi ==> at (k + d) = EL k src.bb_instructions) ==>
  ^restore_decode_slice Q root at (lo + d) (hi + d)
Proof
  strip_tac >> PURE_REWRITE_TAC [GSYM restore_decode_slice_shift] >>
  Cases_on `lo < hi`
  >| [ALL_TAC, simp_tac bool_ss [LET_THM] >> rpt strip_tac >> `F` by decide_tac] >>
  `lo < limit /\ lo < LENGTH src.bb_instructions` by decide_tac >>
  `inl_restore_inside opening a mids closing r src lo` by metis_tac[LESS_EQ_REFL] >>
  `?start stop. MEM (src,start,stop) (^restore_decode_slices opening a mids closing r) /\
     start <= lo /\ lo < stop` by metis_tac[restore_decode_slice_positions] >>
  `!k. k < LENGTH src.bb_instructions ==>
      (inl_restore_inside opening a mids closing r src k <=> start <= k /\ k < stop)` by
    metis_tac[restore_decode_slice_positions] >>
  `start < limit /\ start < LENGTH src.bb_instructions /\ start < stop` by decide_tac >>
  `lo <= start` by metis_tac[LESS_EQ_REFL] >>
  `start = lo` by decide_tac >>
  `hi <= stop` by
    (CCONTR_TAC >> `stop < limit /\ stop < LENGTH src.bb_instructions /\ lo <= stop /\ stop < hi`
       by decide_tac >> `~(stop < stop)` by decide_tac >> metis_tac[]) >>
  `^restore_decode_slice P root (\k. EL k src.bb_instructions) lo stop` by
    (qpat_assum `EVERY _ _` (qspec_then `(src,start,stop)` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     asm_simp_tac bool_ss [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND]) >>
  mp_tac (Q.INST [`new` |-> `\k. at (k + d)`, `old` |-> `\k. EL k src.bb_instructions`]
    restore_decode_slice_image) >> impl_tac
  >- (rpt conj_tac
      >- (match_mp_tac (Q.INST [`hi` |-> `stop`] restore_decode_slice_restrict) >>
          conj_tac >> first_assum ACCEPT_TAC)
      >- first_assum ACCEPT_TAC >>
      simp_tac bool_ss [] >> rpt strip_tac >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Triviality restore_no_phi_position:
  EVERY no_phis fn.fn_blocks /\ MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions ==>
  (EL k bb.bb_instructions).inst_opcode <> PHI
Proof
  simp[EVERY_MEM, cfgTransformTheory.no_phis_def] >> metis_tac[EL_MEM]
QED

Triviality restore_decode_windows_chain:
  scfg_chain_hyp fn a b /\ EVERY no_phis fn.fn_blocks /\
  extend_restore_ok fn.fn_blocks opening j mids closing r /\
  extend_decode_window_ok fn opening j mids closing r ==>
  extend_decode_window_ok (scfg_chain fn a b)
    (inl_restore_chain_block a b opening) (inl_restore_chain_index a b opening j)
    (inl_restore_chain_mids a b opening mids closing)
    (inl_restore_chain_block a b closing) (inl_restore_chain_index a b closing r)
Proof
  strip_tac >> qabbrev_tac `image = inl_restore_chain_block a b` >>
  qabbrev_tac `idx = inl_restore_chain_index a b` >>
  qabbrev_tac `newm = inl_restore_chain_mids a b opening mids closing` >>
  qabbrev_tac `width = LENGTH (FRONT a.bb_instructions)` >>
  `wf_function fn /\ MEM a fn.fn_blocks /\ MEM b fn.fn_blocks /\ a.bb_label <> b.bb_label` by
    metis_tac[scfg_chain_old_wf, scfg_chain_hyp_def, lookup_block_member_label, scfg_chain_distinct_labels] >>
  `!s. MEM s fn.fn_blocks ==> (s.bb_label = b.bb_label <=> s = b)` by
    metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `extend_restore_ok (scfg_chain fn a b).fn_blocks (image opening) (idx opening j)
     newm (image closing) (idx closing r)` by metis_tac[Abbr `image`, Abbr `idx`, Abbr `newm`, inl_restore_chain_window] >>
  drule_all_then strip_assume_tac inl_restore_chain_window_roles >>
  `~MEM opening mids /\ ~MEM closing mids` by fs[MEM_MAP] >>
  `~MEM (image opening) newm /\ ~MEM (image closing) newm` by
    simp[Abbr `newm`, inl_restore_chain_mids_def, MEM_FILTER, Abbr `image`] >>
  `j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\ MEM opening fn.fn_blocks` by
    fs[extend_restore_ok_def, LET_THM] >>
  `EL (idx opening j) (image opening).bb_instructions = EL j opening.bb_instructions` by
    (mp_tac (Q.INST [`bb` |-> `opening:basic_block`, `k` |-> `j:num`] inl_restore_chain_point) >>
     impl_tac >- metis_tac[] >> strip_tac >>
     `(EL j opening.bb_instructions).inst_opcode <> PHI` by
       (drule_all (Q.INST [`bb` |-> `opening:basic_block`, `k` |-> `j:num`] restore_no_phi_position) >>
        simp_tac bool_ss []) >>
     simp[Abbr `image`, Abbr `idx`, scfg_phi_image_nonphi]) >>
  PURE_REWRITE_TAC [restore_decode_windows_slices] >> strip_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `P = pointer_derived_vars fn {root}` >>
  qabbrev_tac `Q = pointer_derived_vars (scfg_chain fn a b) {root}` >>
  `Q SUBSET P` by simp[Abbr `P`, Abbr `Q`, inl_restore_chain_derived] >>
  qpat_assum `extend_decode_window_ok fn _ _ _ _ _`
    (mp_tac o REWRITE_RULE [restore_decode_windows_slices]) >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspec_then `root` mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `EVERY (\(bb,lo,hi). ^restore_decode_slice P root (\k. EL k bb.bb_instructions) lo hi)
      (^restore_decode_slices opening j mids closing r)` by
    (qpat_assum `EVERY (\(_,_,_). _) _` mp_tac >> simp_tac bool_ss [Abbr `P`]) >>
  `r <= LENGTH closing.bb_instructions` by decide_tac >>
  simp_tac bool_ss [EVERY_MEM, pairTheory.FORALL_PROD] >> rpt gen_tac >> strip_tac >>
  rename1 `MEM (bb:basic_block,lo:num,hi:num) _` >>
  simp_tac bool_ss [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  `idx closing r <= LENGTH (image closing).bb_instructions` by fs[extend_restore_ok_def, LET_THM] >>
  `hi <= LENGTH bb.bb_instructions /\ !k. k < LENGTH bb.bb_instructions ==>
    (inl_restore_inside (image opening) (idx opening j) newm (image closing) (idx closing r) bb k <=>
     lo <= k /\ k < hi)` by metis_tac[restore_decode_slice_positions] >>
  `MEM bb (scfg_chain fn a b).fn_blocks` by
    (qpat_x_assum `MEM (bb,lo,hi) _` mp_tac >>
     `MEM (image opening) (scfg_chain fn a b).fn_blocks /\
      MEM (image closing) (scfg_chain fn a b).fn_blocks /\
      EVERY (\bb. MEM bb (scfg_chain fn a b).fn_blocks) newm` by fs[extend_restore_ok_def, LET_THM] >>
     IF_CASES_TAC >> fs[MEM_MAP, MEM_APPEND, EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `at = \k. EL k bb.bb_instructions` >>
  `^restore_decode_slice Q root at lo hi` suffices_by simp_tac bool_ss [Abbr `at`] >>
  `!s d lim l h. MEM s fn.fn_blocks /\ image s = bb /\ (s = a ==> lim <= width) /\
    lim <= LENGTH s.bb_instructions /\ (if s = b then d = width else d = 0) /\ h <= lim /\
    (!k. k < lim ==> (lo <= k + d /\ k + d < hi <=> l <= k /\ k < h)) ==>
    ^restore_decode_slice Q root at (l + d) (h + d)` by
    (rpt gen_tac >> strip_tac >>
     `!k. k < lim ==> idx s k = k + d` by
       (gen_tac >> strip_tac >> simp[Abbr `idx`, inl_restore_chain_index_def, Abbr `width`] >>
        Cases_on `s = b` >> fs[ADD_COMM]) >>
     `!k. k < lim ==> k + d < LENGTH bb.bb_instructions /\ at (k + d) = EL k s.bb_instructions` by
       (gen_tac >> strip_tac >> `k < LENGTH s.bb_instructions` by decide_tac >>
        `(EL k s.bb_instructions).inst_opcode <> PHI` by
          (drule_all (Q.INST [`bb` |-> `s:basic_block`] restore_no_phi_position) >>
           simp_tac bool_ss []) >>
        mp_tac (Q.INST [`bb` |-> `s:basic_block`] inl_restore_chain_point) >>
        impl_tac >- (rpt strip_tac >> fs[Abbr `width`] >> decide_tac) >>
        strip_tac >>
        `inl_restore_chain_index a b s k = k + d /\ inl_restore_chain_block a b s = bb` by
          (qpat_assum `!k. k < lim ==> idx s k = _` (qspec_then `k` mp_tac) >>
           simp[Abbr `idx`, Abbr `image`]) >>
        qpat_x_assum `EL _ _ = scfg_phi_image _ _ _ _` mp_tac >>
        qpat_assum `inl_restore_chain_index a b s k < _` mp_tac >>
        asm_simp_tac bool_ss [Abbr `at`, scfg_phi_image_nonphi] >> metis_tac[]) >>
     match_mp_tac (Q.INST [`src` |-> `s`, `a` |-> `j`, `limit` |-> `lim`, `P` |-> `P`]
       restore_decode_slice_piece) >>
     asm_simp_tac bool_ss [] >> conj_tac
     >- (qx_gen_tac `pos` >> strip_tac >>
         mp_tac (Q.INST [`src` |-> `s:basic_block`, `k` |-> `pos:num`] inl_restore_chain_inside) >>
         impl_tac >- (rpt strip_tac >> fs[Abbr `width`] >> decide_tac) >>
         fs[Abbr `idx`, Abbr `image`, Abbr `newm`] >> metis_tac[])
     >> metis_tac[LESS_LESS_EQ_TRANS]) >>
  `?s. MEM s fn.fn_blocks /\ s <> b /\ image s = bb` by
    (mp_tac (Q.INST [`bb'` |-> `bb:basic_block`] scfg_chain_mem) >>
     asm_simp_tac bool_ss [] >> strip_tac >>
     rename1 `bb = scfg_chain_block a b old_bb` >> qexists_tac `old_bb` >>
     fs[Abbr `image`, inl_restore_chain_block_def] >> metis_tac[]) >>
  reverse (Cases_on `s = a`)
  >- (`s.bb_label <> a.bb_label /\ s.bb_label <> b.bb_label` by
        metis_tac[venomExecProofsTheory.same_label_same_block] >>
      `LENGTH (image s).bb_instructions = LENGTH s.bb_instructions` by
        (qpat_x_assum `image s = bb` kall_tac >>
         simp[Abbr `image`, inl_restore_chain_block_def, scfg_chain_block_def]) >>
      `hi <= LENGTH s.bb_instructions` by metis_tac[] >>
      qpat_assum `!s d lim l h. _ ==> _` (qspecl_then [`s`,`0`,`LENGTH s.bb_instructions`,`lo`,`hi`] mp_tac) >>
      impl_tac >- asm_simp_tac bool_ss [ADD_CLAUSES, LESS_EQ_REFL] >>
      simp_tac bool_ss [Abbr `Q`, Abbr `at`, ADD_CLAUSES, LET_THM]) >>
  qpat_x_assum `s = a` SUBST_ALL_TAC >>
  `a <> b` by metis_tac[] >>
  `image b = image a /\ LENGTH (image a).bb_instructions = width + LENGTH b.bb_instructions` by
    (qpat_x_assum `image a = bb` kall_tac >>
     simp[Abbr `image`, inl_restore_chain_block_def, Abbr `width`, scfg_chain_block_def]) >>
  `image b = bb /\ LENGTH bb.bb_instructions = width + LENGTH b.bb_instructions` by metis_tac[] >>
  `a.bb_instructions <> []` by metis_tac[scfg_chain_blocks_nonempty] >>
  `width <= LENGTH a.bb_instructions` by simp[Abbr `width`, LENGTH_FRONT] >>
  Cases_on `hi <= width`
  >- (qpat_assum `!s d lim l h. _ ==> _` (qspecl_then [`a`,`0`,`width`,`lo`,`hi`] mp_tac) >>
      impl_tac >- fs[] >> simp_tac bool_ss [ADD_CLAUSES, LET_THM]) >>
  `hi - width <= LENGTH b.bb_instructions /\ hi - width + width = hi` by decide_tac >>
  Cases_on `width <= lo`
  >- (qpat_assum `!s d lim l h. _ ==> _`
        (qspecl_then [`b`,`width`,`LENGTH b.bb_instructions`,`lo - width`,`hi - width`] mp_tac) >>
      impl_tac >- (fs[] >> rpt strip_tac >> decide_tac) >>
      `lo - width + width = lo` by decide_tac >> asm_simp_tac bool_ss [LET_THM]) >>
  match_mp_tac (Q.INST [`cut` |-> `width`] restore_decode_slice_append) >>
  rpt conj_tac
  >- decide_tac
  >- decide_tac
  >- (qpat_assum `!s d lim l h. _ ==> _` (qspecl_then [`a`,`0`,`width`,`lo`,`width`] mp_tac) >>
      impl_tac >- (fs[] >> rpt strip_tac >> decide_tac) >> simp_tac bool_ss [ADD_CLAUSES, LET_THM]) >>
  qpat_assum `!s d lim l h. _ ==> _`
    (qspecl_then [`b`,`width`,`LENGTH b.bb_instructions`,`0`,`hi - width`] mp_tac) >>
  impl_tac >- (fs[] >> rpt strip_tac >> decide_tac) >>
  asm_simp_tac bool_ss [ADD_CLAUSES, LET_THM]
QED

Triviality restore_decode_bypass_image:
  i.inst_opcode <> PHI ==>
  (inl_decode_suffix_opcode (scfg_bypass_image A B target l i) <=> inl_decode_suffix_opcode i) /\
  (!x. MEM (Var x) (scfg_bypass_image A B target l i).inst_operands ==> MEM (Var x) i.inst_operands) /\
  ((MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ADD; LT; ASSERT] \/
    MEM (scfg_bypass_image A B target l i).inst_opcode [MLOAD; ILOAD; SHA3; ADD; LT; ASSERT]) ==>
   scfg_bypass_image A B target l i = i)
Proof
  strip_tac >> Cases_on `is_terminator i.inst_opcode`
  >- (`!j. is_terminator j.inst_opcode ==>
         ~inl_decode_suffix_opcode j /\ ~MEM j.inst_opcode [MLOAD; ILOAD; SHA3; ADD; LT; ASSERT]` by
        (gen_tac >> Cases_on `j.inst_opcode` >>
         simp[inl_decode_suffix_opcode_def, pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def]) >>
      metis_tac[scfg_bypass_image_classes, scfg_bypass_image_var]) >>
  simp[scfg_bypass_image_ordinary]
QED

Theorem restore_decode_slices_bypass:
  scfg_bypass_hyp fn a b out /\ EVERY no_phis fn.fn_blocks /\
  extend_restore_ok fn.fn_blocks opening j mids closing r /\
  extend_decode_window_ok fn opening j mids closing r ==>
  extend_decode_window_ok out (scfg_bypass_block a b opening) j
    (MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids))
    (scfg_bypass_block a b closing) r
Proof
  strip_tac >>
  `wf_function fn` by metis_tac[scfg_bypass_old_static, scfg_static_wf] >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\ EVERY (\bb. MEM bb fn.fn_blocks) mids /\
    j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
    (EL j opening.bb_instructions).inst_opcode = DALLOCA` by fs[extend_restore_ok_def, LET_THM] >>
  qabbrev_tac `image = scfg_bypass_block a b` >>
  `image opening = image closing <=> opening = closing` by
    metis_tac[Abbr `image`, scfg_bypass_block_label, venomExecProofsTheory.same_label_same_block] >>
  `EL j (image opening).bb_instructions = EL j opening.bb_instructions` by
    metis_tac[Abbr `image`, inl_restore_bypass_anchors, MEM] >>
  `!bb. LENGTH (image bb).bb_instructions = LENGTH bb.bb_instructions` by
    simp[Abbr `image`, scfg_bypass_block_def] >>
  PURE_REWRITE_TAC [restore_decode_windows_slices] >> strip_tac >> gen_tac >> strip_tac >>
  qpat_assum `extend_decode_window_ok fn _ _ _ _ _`
    (mp_tac o REWRITE_RULE [restore_decode_windows_slices]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `root` mp_tac) >> impl_tac >- metis_tac[] >> strip_tac >>
  `!bb lo hi. MEM (bb,lo,hi) (^restore_decode_slices opening j mids closing r) ==>
     ^restore_decode_slice (pointer_derived_vars out {root}) root
       (\k. EL k (image bb).bb_instructions) lo hi` suffices_by
    (strip_tac >> simp_tac bool_ss [EVERY_MEM, pairTheory.FORALL_PROD] >>
     rpt gen_tac >> strip_tac >> rename1 `MEM (new_bb:basic_block,lo:num,hi:num) _` >>
     `?src. new_bb = image src /\ MEM (src,lo,hi) (^restore_decode_slices opening j mids closing r)` by
       (qpat_x_assum `!bb lo hi. MEM (bb,lo,hi) _ ==> _` kall_tac >>
        qpat_x_assum `EVERY (\(_,_,_). _) _` kall_tac >>
        Cases_on `opening = closing`
        >- (qexists_tac `closing` >> fs[]) >>
        `image opening <> image closing` by metis_tac[] >>
        qpat_x_assum `MEM (new_bb,lo,hi) _` mp_tac >>
        asm_simp_tac bool_ss [MEM, MEM_MAP, MEM_APPEND, MEM_FILTER, pairTheory.PAIR_EQ] >>
        metis_tac[]) >>
     qpat_assum `!bb lo hi. MEM (bb,lo,hi) _ ==> _` (qspecl_then [`src`,`lo`,`hi`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `new_bb = image src` SUBST_ALL_TAC >>
     simp_tac bool_ss [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND, Abbr `image`]) >>
  rpt gen_tac >> strip_tac >>
  `MEM bb fn.fn_blocks /\ hi <= LENGTH bb.bb_instructions` by
    (qpat_assum `MEM (bb,lo,hi) _` mp_tac >> Cases_on `opening = closing` >>
     fs[MEM_MAP, MEM_APPEND, EVERY_MEM] >> metis_tac[LESS_IMP_LESS_OR_EQ, LESS_EQ_REFL]) >>
  mp_tac (Q.INST [`P` |-> `pointer_derived_vars fn {root}`, `Q` |-> `pointer_derived_vars out {root}`,
    `old` |-> `\k. EL k bb.bb_instructions`, `new` |-> `\k. EL k (image (bb:basic_block)).bb_instructions`]
    restore_decode_slice_image) >> impl_tac
  >- (rpt conj_tac
      >- (qpat_assum `EVERY (\(_,_,_). _) _`
            (qspec_then `(bb,lo,hi)` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
          impl_tac >- first_assum ACCEPT_TAC >>
          simp_tac bool_ss [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND])
      >- metis_tac[inl_restore_bypass_derived] >>
      rpt gen_tac >> strip_tac >> `p < LENGTH bb.bb_instructions` by decide_tac >>
      `(EL p bb.bb_instructions).inst_opcode <> PHI` by
        (drule_all (Q.INST [`k` |-> `p`] restore_no_phi_position) >> simp_tac bool_ss []) >>
      `EL p (image bb).bb_instructions =
         scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) bb.bb_label
           (EL p bb.bb_instructions)` by simp[Abbr `image`, scfg_bypass_block_def, EL_MAP] >>
      asm_simp_tac bool_ss [] >> irule restore_decode_bypass_image >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality restore_inside_block_member:
  extend_restore_ok bbs opening j mids closing r /\
  inl_restore_inside opening j mids closing r bb k ==> MEM bb bbs
Proof
  simp[inl_restore_inside_def, extend_restore_ok_def, LET_THM, EVERY_MEM] >>
  IF_CASES_TAC >> metis_tac[]
QED

Theorem inl_restore_chain_interior_origin:
  scfg_chain_hyp fn a b /\ EVERY no_phis fn.fn_blocks /\
  extend_restore_ok fn.fn_blocks opening j mids closing r /\
  MEM i (inl_restore_interior (inl_restore_chain_block a b opening)
    (inl_restore_chain_index a b opening j) (inl_restore_chain_mids a b opening mids closing)
    (inl_restore_chain_block a b closing) (inl_restore_chain_index a b closing r)) ==>
  MEM i (inl_restore_interior opening j mids closing r)
Proof
  strip_tac >> fs[inl_restore_interior_as_positions] >>
  `MEM bb (scfg_chain fn a b).fn_blocks` by
    metis_tac[inl_restore_chain_window, restore_inside_block_member] >>
  drule_all_then strip_assume_tac inl_restore_chain_point_origin >>
  `(EL j' src.bb_instructions).inst_opcode <> PHI` by metis_tac[restore_no_phi_position] >>
  `inl_restore_inside opening j mids closing r src j'` by metis_tac[inl_restore_chain_inside] >>
  metis_tac[scfg_phi_image_nonphi]
QED

Theorem inl_restore_bypass_interior_origin:
  scfg_bypass_hyp fn a b out /\ extend_restore_ok fn.fn_blocks opening j mids closing r /\
  MEM i (inl_restore_interior (scfg_bypass_block a b opening) j
    (MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids))
    (scfg_bypass_block a b closing) r) /\ MEM i.inst_opcode [NOP; MCOPY] ==>
  MEM i (inl_restore_interior opening j mids closing r)
Proof
  strip_tac >> fs[inl_restore_interior_as_positions] >>
  `MEM bb out.fn_blocks` by metis_tac[inl_restore_bypass_window, restore_inside_block_member] >>
  drule_all (iffLR scfg_bypass_mem) >> strip_tac >> gvs[] >>
  `k < LENGTH bb'.bb_instructions` by fs[] >>
  `inl_restore_inside opening j mids closing r bb' k` by
    (fs[extend_restore_ok_def, LET_THM] >>
     metis_tac[inl_restore_bypass_inside, scfg_bypass_old_static, scfg_static_wf]) >>
  qabbrev_tac `inst = EL k (scfg_bypass_block a b bb').bb_instructions` >>
  `inst = scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) bb'.bb_label
     (EL k bb'.bb_instructions)` by simp[Abbr `inst`, scfg_bypass_block_def, EL_MAP] >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> PHI` by fs[Abbr `inst`, is_terminator_def] >>
  metis_tac[scfg_bypass_image_ordinary_inv]
QED

Theorem inl_restore_chain_forward_writer:
  scfg_chain_hyp fn a b /\ MEM i (fn_insts (scfg_chain fn a b)) /\
  MEM i.inst_opcode [ASSIGN; ALLOCA] ==> MEM i (fn_insts fn)
Proof
  strip_tac >> fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  qpat_assum `MEM i bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  drule_all_then strip_assume_tac inl_restore_chain_point_origin >>
  `(EL j src.bb_instructions).inst_opcode <> PHI` by fs[] >>
  metis_tac[scfg_phi_image_nonphi, EL_MEM]
QED

Theorem inl_restore_bypass_forward_writer:
  scfg_bypass_hyp fn a b out /\ MEM writer (fn_insts out) /\
  MEM writer.inst_opcode [ASSIGN; ALLOCA] ==>
  MEM writer (fn_insts fn)
Proof
  strip_tac >> drule_all_then strip_assume_tac scfg_bypass_inst_image >>
  `~is_terminator writer.inst_opcode /\ writer.inst_opcode <> PHI` by
    fs[is_terminator_def] >>
  `writer = i` by metis_tac[scfg_bypass_image_ordinary_inv] >>
  metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff]
QED

Theorem inl_restore_chain_decode_image:
  scfg_chain_hyp fn a b /\ EVERY no_phis fn.fn_blocks /\
  extend_restore_ok fn.fn_blocks opening j mids closing r /\
  inl_restore_confined fn opening j mids closing r /\
  (EL j opening.bb_instructions).inst_outputs = [v] /\
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v}) /\
  extend_decode_window_ok fn opening j mids closing r ==>
  extend_restore_ok (scfg_chain fn a b).fn_blocks (inl_restore_chain_block a b opening)
    (inl_restore_chain_index a b opening j) (inl_restore_chain_mids a b opening mids closing)
    (inl_restore_chain_block a b closing) (inl_restore_chain_index a b closing r) /\
  inl_restore_confined (scfg_chain fn a b) (inl_restore_chain_block a b opening)
    (inl_restore_chain_index a b opening j) (inl_restore_chain_mids a b opening mids closing)
    (inl_restore_chain_block a b closing) (inl_restore_chain_index a b closing r) /\
  (EL (inl_restore_chain_index a b opening j)
      (inl_restore_chain_block a b opening).bb_instructions).inst_outputs = [v] /\
  inl_restore_redefined_before_use (scfg_chain fn a b)
    (inl_restore_chain_block a b closing) (inl_restore_chain_index a b closing r)
    (pointer_derived_vars (scfg_chain fn a b) {v}) /\
  extend_decode_window_ok (scfg_chain fn a b) (inl_restore_chain_block a b opening)
    (inl_restore_chain_index a b opening j) (inl_restore_chain_mids a b opening mids closing)
    (inl_restore_chain_block a b closing) (inl_restore_chain_index a b closing r)
Proof
  strip_tac >> rpt conj_tac
  >- metis_tac[inl_restore_chain_window]
  >- metis_tac[inl_restore_chain_confined]
  >- (`MEM opening fn.fn_blocks /\ j < LENGTH opening.bb_instructions` by fs[extend_restore_ok_def, LET_THM] >>
      `opening = a ==> j < LENGTH (FRONT a.bb_instructions)` by
        (drule_all inl_restore_chain_window_roles >> metis_tac[]) >>
      mp_tac (Q.INST [`bb` |-> `opening:basic_block`, `k` |-> `j:num`] inl_restore_chain_point) >> simp[])
  >- (drule_all_then strip_assume_tac inl_restore_chain_window_roles >>
      `MEM closing fn.fn_blocks` by fs[extend_restore_ok_def, LET_THM] >>
      metis_tac[inl_restore_chain_redefined, inl_restore_chain_derived]) >>
  metis_tac[restore_decode_windows_chain]
QED

Theorem inl_restore_bypass_setfmp_origin:
  scfg_bypass_hyp fn a b out /\ MEM closing out.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
  ?src. MEM src fn.fn_blocks /\ r < LENGTH src.bb_instructions /\
    (EL r src.bb_instructions).inst_opcode = SETFMP /\ closing = scfg_bypass_block a b src
Proof
  strip_tac >> drule_all (iffLR scfg_bypass_mem) >> strip_tac >> gvs[] >>
  qexists_tac `bb` >> fs[scfg_bypass_block_def] >>
  qpat_x_assum `(EL r (MAP _ _)).inst_opcode = SETFMP` mp_tac >> simp[EL_MAP] >>
  mp_tac (Q.INST [`A` |-> `a.bb_label`, `B` |-> `b.bb_label`,
    `target` |-> `HD (bb_succs b)`, `l` |-> `bb.bb_label`, `i` |-> `EL r bb.bb_instructions`]
    scfg_bypass_image_opcode) >> strip_tac >> fs[]
QED

Theorem inl_restore_discipline_chain:
  scfg_chain_hyp fn a b /\ inl_restore_discipline fn ==>
  inl_restore_discipline (scfg_chain fn a b)
Proof
  strip_tac >> simp[inl_restore_discipline_def] >> rpt strip_tac >>
  drule_all_then strip_assume_tac inl_restore_chain_point_origin >>
  `(EL j src.bb_instructions).inst_opcode = SETFMP` by metis_tac[scfg_phi_image_opcode] >>
  qpat_x_assum `inl_restore_discipline fn` (mp_tac o REWRITE_RULE [inl_restore_discipline_def]) >>
  disch_then (qspecl_then [`src`, `j`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `extend_restore_ok fn.fn_blocks opening alloc_idx mids src j` >>
  qexistsl_tac [`inl_restore_chain_block a b opening`, `inl_restore_chain_index a b opening alloc_idx`,
    `inl_restore_chain_mids a b opening mids src`, `v`] >>
  asm_rewrite_tac[] >>
  rpt conj_tac
  >- metis_tac[inl_restore_chain_window]
  >- metis_tac[inl_restore_chain_confined]
  >- (`MEM opening fn.fn_blocks /\ alloc_idx < LENGTH opening.bb_instructions` by
        fs[extend_restore_ok_def, LET_THM] >>
      `(opening = a ==> alloc_idx < LENGTH (FRONT a.bb_instructions))` by
        (drule_all inl_restore_chain_window_roles >> metis_tac[]) >>
      mp_tac (Q.INST [`bb` |-> `opening:basic_block`, `k` |-> `alloc_idx:num`] inl_restore_chain_point) >>
      simp[]) >>
  metis_tac[inl_restore_chain_redefined, inl_restore_chain_derived]
QED

Theorem inl_restore_collapse_dfs[local]:
  scfg_normalized fn /\ inl_restore_discipline fn ==>
  inl_restore_discipline (FST (collapse_dfs fn lm visited lbl))
Proof
  strip_tac >>
  mp_tac (Q.INST [`R` |-> `\f g. scfg_normalized g /\
    (inl_restore_discipline f ==> inl_restore_discipline g)`] scfg_collapse_joint_relation) >>
  BETA_TAC >> impl_tac
  >- (simp[] >> conj_tac
      >- metis_tac[scfg_chain_normalized, inl_restore_discipline_chain] >>
      rpt strip_tac >> drule_all scfg_try_bypass_choice >> strip_tac >>
      metis_tac[scfg_bypass_normalized, inl_restore_discipline_bypass]) >>
  disch_then (mp_tac o CONJUNCT1) >>
  disch_then (qspecl_then [`fn`, `lm`, `visited`, `lbl`] mp_tac) >> simp[]
QED

Triviality scfg_collapse_preserves_no_phis:
  (!fn a b. scfg_chain_hyp fn a b /\ EVERY no_phis fn.fn_blocks /\ P fn ==>
    P (scfg_chain fn a b)) /\
  (!fn a b out. scfg_bypass_hyp fn a b out /\ EVERY no_phis fn.fn_blocks /\ P fn ==> P out) ==>
  !fn lm visited lbl. scfg_normalized fn /\ EVERY no_phis fn.fn_blocks /\ P fn ==>
    P (FST (collapse_dfs fn lm visited lbl))
Proof
  strip_tac >>
  mp_tac (Q.INST [`R` |-> `\f g. scfg_normalized g /\
    (EVERY no_phis f.fn_blocks /\ P f ==> EVERY no_phis g.fn_blocks /\ P g)`]
    scfg_collapse_joint_relation) >>
  BETA_TAC >> impl_tac
  >- (simp[] >> conj_tac
      >- (rpt strip_tac
          >- metis_tac[scfg_chain_normalized]
          >- (simp[scfg_chain_def] >> irule chain_merge_no_phi >> fs[scfg_chain_hyp_def]) >>
          metis_tac[])
      >> rpt strip_tac
      >- (drule_all scfg_try_bypass_choice >> strip_tac >> metis_tac[scfg_bypass_normalized])
      >- metis_tac[try_bypass_no_phi, lookup_block_member_label, EVERY_MEM] >>
      drule_all scfg_try_bypass_choice >> strip_tac >> metis_tac[]) >>
  disch_then (mp_tac o CONJUNCT1) >> metis_tac[]
QED

Triviality scfg_round_preserves_no_phi_property:
  (!fn. wf_function fn /\
    EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
      get_successors (LAST bb.bb_instructions)) fn.fn_blocks /\ P fn ==>
    P (remove_unreachable_blocks fn)) /\
  (!fn lm visited lbl. scfg_normalized fn /\ EVERY no_phis fn.fn_blocks /\ P fn ==>
    P (FST (collapse_dfs fn lm visited lbl))) /\
  scfg_static fn /\ EVERY no_phis fn.fn_blocks /\ P fn ==>
  P (FST (simplify_cfg_round_with_labels fn))
Proof
  strip_tac >> Cases_on `fn_entry_label fn`
  >- simp[simplify_cfg_round_with_labels_def] >>
  qabbrev_tac `clean = remove_unreachable_blocks fn` >>
  `EVERY no_phis clean.fn_blocks` by
    (simp[Abbr `clean`, remove_unreachable_blocks_def] >> fs[EVERY_MEM, MEM_FILTER]) >>
  `fix_all_phis clean = clean` by simp[fix_all_phis_no_phi_identity] >>
  `scfg_normalized clean /\ P clean` by
    (`wf_function fn` by metis_tac[scfg_static_wf] >>
     `EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
       get_successors (LAST bb.bb_instructions)) fn.fn_blocks` by simp[inl_restore_scfg_block_shape] >>
     metis_tac[Abbr `clean`, scfg_normalized_cleanup]) >>
  Cases_on `collapse_dfs clean [] [] x` >> PairCases_on `r` >>
  `scfg_normalized q /\ P q` by metis_tac[scfg_collapse_normalized, pairTheory.FST] >>
  `EVERY no_phis q.fn_blocks` by metis_tac[collapse_dfs_no_phi, pairTheory.FST] >>
  `ALL_DISTINCT (fn_labels clean)` by metis_tac[scfg_normalized_static, scfg_static_wf, wf_function_def] >>
  `subst_block_labels_fn r0 q = q` by metis_tac[scfg_collapse_subst_identity] >>
  Cases_on `r0 = []` >>
  simp[simplify_cfg_round_with_labels_def, GSYM (Abbr `clean`),
       fix_all_phis_no_phi_identity, remove_unreachable_blocks_normalized_identity]
QED

Theorem inl_restore_iter_from_round[local]:
  (!fn. scfg_static fn /\ P fn ==> P (FST (simplify_cfg_round_with_labels fn))) ==>
  !n fn. scfg_static fn /\ P fn ==> P (FST (simplify_cfg_iter_with_labels n fn))
Proof
  strip_tac >> Induct >- simp[simplify_cfg_iter_with_labels_def] >>
  gen_tac >> strip_tac >>
  Cases_on `simplify_cfg_round_with_labels fn` >>
  `scfg_static q` by
    metis_tac[scfg_round_contract, scfg_collapse_contract_def, scfg_normalized_static, pairTheory.FST] >>
  `P q` by metis_tac[pairTheory.FST] >>
  Cases_on `q.fn_blocks = fn.fn_blocks` >- simp[simplify_cfg_iter_with_labels_def] >>
  Cases_on `simplify_cfg_iter_with_labels n q` >>
  simp[simplify_cfg_iter_with_labels_def] >>
  metis_tac[pairTheory.FST]
QED

Theorem scfg_preserves_no_phi_property:
  (!fn. wf_function fn /\
    EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
      get_successors (LAST bb.bb_instructions)) fn.fn_blocks /\ P fn ==>
    P (remove_unreachable_blocks fn)) /\
  (!fn a b. scfg_chain_hyp fn a b /\ EVERY no_phis fn.fn_blocks /\ P fn ==>
    P (scfg_chain fn a b)) /\
  (!fn a b out. scfg_bypass_hyp fn a b out /\ EVERY no_phis fn.fn_blocks /\ P fn ==> P out) /\
  scfg_static fn /\ EVERY no_phis fn.fn_blocks /\ P fn ==>
  P (simplify_cfg_fn fn)
Proof
  strip_tac >>
  `!fn lm visited lbl. scfg_normalized fn /\ EVERY no_phis fn.fn_blocks /\ P fn ==>
    P (FST (collapse_dfs fn lm visited lbl))` by metis_tac[scfg_collapse_preserves_no_phis] >>
  mp_tac (Q.INST [`P` |-> `\f. EVERY no_phis f.fn_blocks /\ P f`]
    inl_restore_iter_from_round) >>
  BETA_TAC >> impl_tac
  >- metis_tac[scfg_round_preserves_no_phi_property, simplify_cfg_round_no_phi] >>
  disch_then (qspecl_then [`LENGTH fn.fn_blocks`, `fn`] mp_tac) >>
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def]
QED

Theorem inl_restore_discipline_simplify_cfg_no_phis:
  scfg_static fn /\ EVERY no_phis fn.fn_blocks /\ inl_restore_discipline fn ==>
  inl_restore_discipline (simplify_cfg_fn fn)
Proof
  metis_tac[scfg_preserves_no_phi_property, inl_restore_discipline_remove_unreachable,
            inl_restore_discipline_chain, inl_restore_discipline_bypass]
QED

Definition inl_restore_fix_block_def:
  inl_restore_fix_block fn bb = fix_phis_in_block (pred_labels fn bb.bb_label) bb
End

Theorem inl_restore_fix_block_label[local,simp]:
  (inl_restore_fix_block fn bb).bb_label = bb.bb_label
Proof
  simp[inl_restore_fix_block_def, simplifyCfgLabelPropsTheory.bb_label_fix_phis_in_block]
QED

Theorem inl_restore_fix_blocks[local]:
  (fix_all_phis fn).fn_blocks = MAP (inl_restore_fix_block fn) fn.fn_blocks
Proof
  simp[fix_all_phis_def, MAP_EQ_f, inl_restore_fix_block_def]
QED

Theorem inl_restore_fix_block_length[local]:
  bb_well_formed bb ==>
  LENGTH (inl_restore_fix_block fn bb).bb_instructions = LENGTH bb.bb_instructions
Proof
  strip_tac >> simp[inl_restore_fix_block_def] >>
  irule scfg_fix_phis_length >>
  qexistsl_tac [`TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions`,
    `DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions`] >>
  simp[TAKE_DROP] >> irule scfg_phi_suffix_nonphi >> fs[bb_well_formed_def]
QED

Theorem inl_restore_fix_block_nonphi[local]:
  bb_well_formed bb /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode <> PHI ==>
  EL k (inl_restore_fix_block fn bb).bb_instructions = EL k bb.bb_instructions
Proof
  strip_tac >>
  qabbrev_tac `m = phi_prefix_length bb.bb_instructions` >>
  `m <= k` by
    (CCONTR_TAC >> `k < m` by decide_tac >>
     metis_tac[Abbr `m`, venomExecProofsTheory.phi_prefix_length_el_phi]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP m bb.bb_instructions)` by
    (fs[Abbr `m`, bb_well_formed_def] >> irule scfg_phi_suffix_nonphi >> first_assum ACCEPT_TAC) >>
  `LENGTH (TAKE m bb.bb_instructions) = m` by
    simp[LENGTH_TAKE, Abbr `m`, venomExecProofsTheory.phi_prefix_length_le] >>
  `k - m < LENGTH (DROP m bb.bb_instructions) /\ m + (k - m) = k` by
    (simp[] >> decide_tac) >>
  mp_tac (Q.INST [`ps` |-> `TAKE m bb.bb_instructions`, `tail` |-> `DROP m bb.bb_instructions`,
       `actual_preds` |-> `pred_labels fn bb.bb_label`, `k` |-> `k - m`] scfg_fix_phis_tail_el) >>
  simp[inl_restore_fix_block_def, EL_DROP, TAKE_DROP]
QED

Theorem inl_restore_fix_derived[local]:
  pointer_derived_vars (fix_all_phis fn) {v} SUBSET pointer_derived_vars fn {v}
Proof
  irule inl_restore_pointer_edges_subset >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, inl_restore_fix_blocks,
       MEM_MAP, PULL_EXISTS, inl_restore_fix_block_def, fix_phis_in_block_mem] >>
  rpt strip_tac >> gvs[] >>
  rename1 `MEM old bb.bb_instructions` >>
  qexistsl_tac [`old`,`bb`] >> simp[] >>
  `MEM (Var x) old.inst_operands` by metis_tac[fix_phi_inst_var_subset] >>
  `MEM y old.inst_outputs` by metis_tac[fix_phi_inst_outputs, MEM] >>
  Cases_on `old.inst_opcode = PHI` >> gvs[is_pointer_preserving_op_def, fix_phi_inst_non_phi]
QED

Theorem inl_restore_fix_block_inj[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ MEM cb fn.fn_blocks ==>
  (inl_restore_fix_block fn bb = inl_restore_fix_block fn cb <=> bb = cb)
Proof
  strip_tac >> eq_tac >> strip_tac >> simp[] >>
  `bb.bb_label = cb.bb_label` by metis_tac[inl_restore_fix_block_label] >>
  metis_tac[venomExecProofsTheory.same_label_same_block]
QED

Theorem inl_restore_fix_inside[local]:
  wf_function fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids /\ MEM bb fn.fn_blocks ==>
  (inl_restore_inside (inl_restore_fix_block fn opening) j (MAP (inl_restore_fix_block fn) mids)
    (inl_restore_fix_block fn closing) r (inl_restore_fix_block fn bb) k <=>
   inl_restore_inside opening j mids closing r bb k)
Proof
  strip_tac >>
  `!a b. MEM a fn.fn_blocks /\ MEM b fn.fn_blocks ==>
    (inl_restore_fix_block fn a = inl_restore_fix_block fn b <=> a = b)` by metis_tac[inl_restore_fix_block_inj] >>
  `MEM (inl_restore_fix_block fn bb) (MAP (inl_restore_fix_block fn) mids) <=> MEM bb mids` by
    (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  simp[inl_restore_inside_def]
QED

Theorem inl_restore_fix_region[local]:
  wf_function fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids ==>
  (inl_restore_cfg_region (fix_all_phis fn).fn_blocks
    (inl_restore_fix_block fn opening) (MAP (inl_restore_fix_block fn) mids)
    (inl_restore_fix_block fn closing) <=>
   inl_restore_cfg_region fn.fn_blocks opening mids closing)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels (fix_all_phis fn))` by
    metis_tac[fix_all_phis_wf, wf_function_def] >>
  `(HD (fix_all_phis fn).fn_blocks).bb_label = (HD fn.fn_blocks).bb_label` by
    (Cases_on `fn.fn_blocks` >> fs[inl_restore_fix_blocks]) >>
  mp_tac (Q.INST [`fn` |-> `fix_all_phis fn`, `opening` |-> `inl_restore_fix_block fn opening`,
    `closing` |-> `inl_restore_fix_block fn closing`, `mids` |-> `MAP (inl_restore_fix_block fn) mids`]
    inl_restore_cfg_region_by_label) >>
  impl_tac >- (fs[inl_restore_fix_blocks, MEM_MAP, EVERY_MAP, EVERY_MEM] >> metis_tac[]) >>
  disch_then (fn th => REWRITE_TAC[th]) >>
  mp_tac inl_restore_cfg_region_by_label >> impl_tac >- simp[] >>
  disch_then (fn th => REWRITE_TAC[th]) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, scfg_fix_all_phis_edge]
QED

Theorem inl_restore_fix_interior[local]:
  wf_function fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids /\
  EVERY (\i. i.inst_opcode <> PHI) (inl_restore_interior opening j mids closing r) ==>
  (MEM i (inl_restore_interior (inl_restore_fix_block fn opening) j
    (MAP (inl_restore_fix_block fn) mids) (inl_restore_fix_block fn closing) r) <=>
   MEM i (inl_restore_interior opening j mids closing r))
Proof
  strip_tac >>
  `!bb k. inl_restore_inside opening j mids closing r bb k ==> MEM bb fn.fn_blocks` by
    (simp[inl_restore_inside_def] >> rpt gen_tac >> IF_CASES_TAC >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!k bb. inl_restore_inside (inl_restore_fix_block fn opening) j (MAP (inl_restore_fix_block fn) mids)
      (inl_restore_fix_block fn closing) r bb k ==>
    ?src. MEM src fn.fn_blocks /\ bb = inl_restore_fix_block fn src` by
    (simp[inl_restore_inside_def] >> rpt gen_tac >> IF_CASES_TAC >>
     simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!bb k. MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\ inl_restore_inside opening j mids closing r bb k ==>
     EL k (inl_restore_fix_block fn bb).bb_instructions = EL k bb.bb_instructions` by
    (rpt strip_tac >> irule inl_restore_fix_block_nonphi >>
     simp[] >> conj_tac >- metis_tac[venomExecProofsTheory.wf_function_bb_well_formed] >>
     `MEM (EL k bb.bb_instructions) (inl_restore_interior opening j mids closing r)` by
       metis_tac[inl_restore_interior_as_positions] >>
     fs[EVERY_MEM]) >>
  EQ_TAC >> simp[inl_restore_interior_as_positions] >> strip_tac
  >- (qpat_x_assum `!k bb. inl_restore_inside _ _ _ _ _ bb k ==> ?src. _`
        (qspecl_then [`k`,`bb`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      `bb_well_formed src` by metis_tac[venomExecProofsTheory.wf_function_bb_well_formed] >>
      `k < LENGTH src.bb_instructions` by metis_tac[inl_restore_fix_block_length] >>
      `inl_restore_inside opening j mids closing r src k` by metis_tac[inl_restore_fix_inside] >>
      qexistsl_tac [`src`,`k`] >> metis_tac[]) >>
  `MEM bb fn.fn_blocks` by metis_tac[] >>
  `bb_well_formed bb` by metis_tac[venomExecProofsTheory.wf_function_bb_well_formed] >>
  qexistsl_tac [`inl_restore_fix_block fn bb`,`k`] >>
  metis_tac[inl_restore_fix_block_length, inl_restore_fix_inside]
QED

Theorem inl_restore_fix_window[local]:
  wf_function fn /\
  EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
     get_successors (LAST bb.bb_instructions)) fn.fn_blocks /\
  EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
     get_successors (LAST bb.bb_instructions)) (fix_all_phis fn).fn_blocks /\
  extend_restore_ok fn.fn_blocks opening j mids closing r ==>
  extend_restore_ok (fix_all_phis fn).fn_blocks
    (inl_restore_fix_block fn opening) j (MAP (inl_restore_fix_block fn) mids)
    (inl_restore_fix_block fn closing) r
Proof
  strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\ EVERY (\bb. MEM bb fn.fn_blocks) mids /\
    j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  mp_tac (Q.INST [`bbs` |-> `fn.fn_blocks`, `a` |-> `j:num`] inl_restore_window_cfg) >>
  impl_tac >- simp[] >>
  disch_then (fn th => qpat_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (iffLR th))) >>
  `bb_well_formed opening /\ bb_well_formed closing` by fs[EVERY_MEM] >>
  `EL j (inl_restore_fix_block fn opening).bb_instructions = EL j opening.bb_instructions /\
    EL r (inl_restore_fix_block fn closing).bb_instructions = EL r closing.bb_instructions` by
    simp[inl_restore_fix_block_nonphi] >>
  `MEM (inl_restore_fix_block fn opening) (fix_all_phis fn).fn_blocks /\
   MEM (inl_restore_fix_block fn closing) (fix_all_phis fn).fn_blocks /\
   EVERY (\bb. MEM bb (fix_all_phis fn).fn_blocks) (MAP (inl_restore_fix_block fn) mids)` by
    (fs[inl_restore_fix_blocks, MEM_MAP, EVERY_MAP, EVERY_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`a` |-> `j:num`, `bbs` |-> `(fix_all_phis fn).fn_blocks`,
    `opening` |-> `inl_restore_fix_block fn opening`, `closing` |-> `inl_restore_fix_block fn closing`,
    `mids` |-> `MAP (inl_restore_fix_block fn) mids`] inl_restore_window_cfg) >>
  impl_tac >- simp[inl_restore_fix_block_length] >>
  disch_then (fn th => REWRITE_TAC[th]) >> qexists_tac `v` >> simp[] >>
  `EVERY (\i. i.inst_opcode <> PHI) (inl_restore_interior opening j mids closing r)` by
    fs[EVERY_MEM] >>
  simp[EVERY_MEM, inl_restore_fix_interior, inl_restore_fix_block_inj, inl_restore_fix_region] >>
  Cases_on `opening = closing` >> gvs[EVERY_MEM]
QED

Theorem inl_restore_window_phi_no_read:
  extend_restore_ok fn.fn_blocks opening j mids closing r /\
  inl_restore_confined fn opening j mids closing r /\
  (EL j opening.bb_instructions).inst_outputs = [v] /\
  w IN pointer_derived_vars fn {v} /\ MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==>
  ~MEM (Var w) i.inst_operands
Proof
  strip_tac >> strip_tac >>
  qpat_x_assum `inl_restore_confined _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_restore_confined_def]) >> gvs[] >>
  qpat_x_assum `!i w. _` (qspecl_then [`i`,`w`] mp_tac) >> simp[] >>
  fs[extend_restore_ok_def, inl_restore_interior_def, LET_THM, EVERY_MEM] >>
  rpt conj_tac >> strip_tac >> gvs[] >> first_x_assum drule >> simp[]
QED

Theorem inl_restore_window_phi_no_write[local]:
  ssa_form fn /\ extend_restore_ok fn.fn_blocks opening j mids closing r /\
  inl_restore_confined fn opening j mids closing r /\
  (EL j opening.bb_instructions).inst_outputs = [v] /\
  MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\ w IN pointer_derived_vars fn {v} ==>
  ~MEM w i.inst_outputs
Proof
  strip_tac >>
  `!w. w IN pointer_derived_vars fn {v} ==>
    w IN pointer_derived_vars fn {v} /\ ~MEM w i.inst_outputs` suffices_by metis_tac[] >>
  ho_match_mp_tac lowerDloadPtrClosureTheory.pointer_derived_vars_induction >>
  simp[pointerConfinedPropsTheory.roots_in_pointer_derived_vars] >> conj_tac
  >- (strip_tac >>
      `MEM (EL j opening.bb_instructions) (fn_insts fn) /\
        (EL j opening.bb_instructions).inst_opcode = DALLOCA` by
        (fs[extend_restore_ok_def, LET_THM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
         metis_tac[EL_MEM]) >>
      `i = EL j opening.bb_instructions` by
        (fs[fn_insts_def] >> metis_tac[venomWfPropsTheory.ssa_outputs_same_inst, MEM]) >>
      fs[]) >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- metis_tac[lowerDloadPtrClosureTheory.pointer_derived_vars_edge, FINITE_SING] >>
  strip_tac >>
  rename1 `is_pointer_preserving_op producer.inst_opcode` >>
  `producer = i` by (fs[fn_insts_def] >> metis_tac[venomWfPropsTheory.ssa_outputs_same_inst]) >>
  metis_tac[inl_restore_window_phi_no_read]
QED

Theorem inl_restore_fix_phi_point[local]:
  bb_well_formed bb /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode = PHI ==>
  ?i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
    EL k (inl_restore_fix_block fn bb).bb_instructions = fix_phi_inst (pred_labels fn bb.bb_label) i
Proof
  strip_tac >>
  qabbrev_tac `m = phi_prefix_length bb.bb_instructions` >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP m bb.bb_instructions)` by
    (fs[Abbr `m`, bb_well_formed_def] >> irule scfg_phi_suffix_nonphi >> first_assum ACCEPT_TAC) >>
  `k < m` by
    (CCONTR_TAC >>
     `k - m < LENGTH (DROP m bb.bb_instructions) /\ m + (k - m) = k` by (simp[] >> decide_tac) >>
     qpat_x_assum `EVERY _ (DROP _ _)`
       (qspec_then `k - m` mp_tac o REWRITE_RULE [EVERY_EL]) >> simp[EL_DROP]) >>
  qabbrev_tac `ps = TAKE m bb.bb_instructions` >>
  qabbrev_tac `tail = DROP m bb.bb_instructions` >>
  qabbrev_tac `front =
     MAP (fix_phi_inst (pred_labels fn bb.bb_label))
       (FILTER (\i. (fix_phi_inst (pred_labels fn bb.bb_label) i).inst_opcode = PHI) ps) ++
     MAP (fix_phi_inst (pred_labels fn bb.bb_label))
       (FILTER (\i. (fix_phi_inst (pred_labels fn bb.bb_label) i).inst_opcode <> PHI) ps)` >>
  `bb.bb_instructions = ps ++ tail` by simp[Abbr `ps`, Abbr `tail`, TAKE_DROP] >>
  `(inl_restore_fix_block fn bb).bb_instructions = front ++ tail` by
    (qunabbrev_tac `front` >> PURE_REWRITE_TAC [inl_restore_fix_block_def] >>
     irule simplifyCfgPhiBlockSemanticsTheory.scfg_fix_phis_partition_instructions >>
     asm_rewrite_tac[] >> qexists_tac `ps` >> asm_rewrite_tac[]) >>
  `LENGTH front = m` by
    (drule inl_restore_fix_block_length >> simp[] >>
     `LENGTH ps = m` by
       simp[Abbr `ps`, Abbr `m`, LENGTH_TAKE, venomExecProofsTheory.phi_prefix_length_le] >>
     metis_tac[LENGTH_APPEND, arithmeticTheory.EQ_ADD_RCANCEL]) >>
  `MEM (EL k front) front` by simp[EL_MEM] >>
  pop_assum mp_tac >>
  simp[Abbr `front`, MEM_MAP, MEM_FILTER, PULL_EXISTS, EL_APPEND_EQN] >>
  strip_tac >> qexists_tac `y` >>
  `MEM y bb.bb_instructions` by metis_tac[MEM_APPEND] >>
  `y.inst_opcode = PHI` by
    (mp_tac (Q.SPEC `bb.bb_instructions` analysisSimProofsBaseTheory.phi_prefix_all_phi) >>
     fs[EVERY_MEM, Abbr `ps`, Abbr `m`]) >>
  simp[]
QED

Theorem inl_restore_fix_lookup_point[local]:
  wf_function fn /\ lookup_block l (fix_all_phis fn).fn_blocks = SOME bb /\
  get_instruction bb k = SOME inst ==>
  ?src old. lookup_block l fn.fn_blocks = SOME src /\ get_instruction src k = SOME old /\
    MEM old (fn_insts fn) /\ (old.inst_opcode <> PHI ==> inst = old) /\
    (old.inst_opcode = PHI ==>
      ?p. MEM p (fn_insts fn) /\ p.inst_opcode = PHI /\
          inst = fix_phi_inst (pred_labels fn src.bb_label) p)
Proof
  simp[scfg_fix_all_phis_lookup, GSYM inl_restore_fix_block_def, AllCaseEqs()] >>
  strip_tac >>
  rename1 `lookup_block l fn.fn_blocks = SOME src` >>
  `MEM src fn.fn_blocks /\ bb_well_formed src` by
    metis_tac[lookup_block_member_label, venomExecProofsTheory.wf_function_bb_well_formed] >>
  `k < LENGTH src.bb_instructions /\
    EL k (inl_restore_fix_block fn src).bb_instructions = inst` by
    (qpat_x_assum `bb = inl_restore_fix_block fn src` SUBST_ALL_TAC >>
     fs[get_instruction_def, AllCaseEqs(), inl_restore_fix_block_length]) >>
  qexistsl_tac [`src`,`EL k src.bb_instructions`] >>
  simp[get_instruction_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `MEM (EL k src.bb_instructions) src.bb_instructions` by simp[EL_MEM] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[inl_restore_fix_block_nonphi] >>
  strip_tac >> drule_all inl_restore_fix_phi_point >> strip_tac >> metis_tac[]
QED

Theorem inl_restore_fix_steps[local]:
  wf_function fn /\ (!i. MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==> ~MEM w i.inst_outputs) /\
  inl_restore_unwritten_edge (fix_all_phis fn) w p q ==>
  inl_restore_unwritten_edge fn w p q
Proof
  Cases_on `p` >> rename1 `(l,k)` >>
  simp[inl_restore_unwritten_edge_def, PULL_EXISTS] >> rpt strip_tac >>
  drule_all_then strip_assume_tac inl_restore_fix_lookup_point >>
  qexistsl_tac [`src`,`old`] >> simp[] >>
  Cases_on `old.inst_opcode = PHI` >> gvs[]
  >- (`~is_terminator (fix_phi_inst (pred_labels fn src.bb_label) p).inst_opcode` by
        (PURE_REWRITE_TAC [simplifyCfgStructTheory.fix_phi_inst_terminator] >> simp[is_terminator_def]) >>
      qpat_x_assum `if is_terminator _ then _ else _` mp_tac >>
      asm_simp_tac bool_ss [] >> simp[is_terminator_def]) >>
  metis_tac[]
QED

Theorem inl_restore_fix_redefined[local]:
  wf_function fn /\ ssa_form fn /\ extend_restore_ok fn.fn_blocks opening j mids closing r /\
  inl_restore_confined fn opening j mids closing r /\
  (EL j opening.bb_instructions).inst_outputs = [v] /\
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v}) ==>
  inl_restore_redefined_before_use (fix_all_phis fn) (inl_restore_fix_block fn closing) r
    (pointer_derived_vars (fix_all_phis fn) {v})
Proof
  simp[inl_restore_redefined_before_use_def] >> rpt strip_tac >>
  rename1 `w IN pointer_derived_vars (fix_all_phis fn) {v}` >>
  `w IN pointer_derived_vars fn {v}` by
    (mp_tac (Q.INST [`v` |-> `v:string`] inl_restore_fix_derived) >> simp[SUBSET_DEF]) >>
  `!i. MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==> ~MEM w i.inst_outputs` by
    (rpt strip_tac >> metis_tac[inl_restore_window_phi_no_write]) >>
  `RTC (inl_restore_unwritten_edge fn w) (closing.bb_label,SUC r) (lbl,k)` by
    (qpat_x_assum `RTC (inl_restore_unwritten_edge (fix_all_phis fn) w) _ _` mp_tac >>
     match_mp_tac RTC_MONOTONE >> metis_tac[inl_restore_fix_steps]) >>
  drule_all_then strip_assume_tac inl_restore_fix_lookup_point >>
  Cases_on `old.inst_opcode = PHI`
  >- (qpat_x_assum `old.inst_opcode = PHI ==> _` mp_tac >> simp[] >> strip_tac >>
      metis_tac[fix_phi_inst_var_subset, inl_restore_window_phi_no_read]) >>
  metis_tac[]
QED

Theorem inl_restore_fix_confined[local]:
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening j mids closing r /\
  inl_restore_confined fn opening j mids closing r /\ (EL j opening.bb_instructions).inst_outputs = [v] ==>
  inl_restore_confined (fix_all_phis fn) (inl_restore_fix_block fn opening) j
    (MAP (inl_restore_fix_block fn) mids) (inl_restore_fix_block fn closing) r
Proof
  strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\ EVERY (\bb. MEM bb fn.fn_blocks) mids /\
    j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
    (EL j opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP /\
    EVERY (\i. i.inst_opcode <> PHI) (inl_restore_interior opening j mids closing r)` by
    fs[extend_restore_ok_def, LET_THM, inl_restore_interior_def, EVERY_MEM] >>
  `bb_well_formed opening /\ bb_well_formed closing` by
    metis_tac[venomExecProofsTheory.wf_function_bb_well_formed] >>
  `EL j (inl_restore_fix_block fn opening).bb_instructions = EL j opening.bb_instructions /\
   EL r (inl_restore_fix_block fn closing).bb_instructions = EL r closing.bb_instructions` by
    simp[inl_restore_fix_block_nonphi] >>
  simp[inl_restore_confined_def, fn_insts_def, MEM_fn_insts_blocks_iff, inl_restore_fix_blocks,
    MEM_MAP, PULL_EXISTS, inl_restore_fix_block_def, fix_phis_in_block_mem] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM old src.bb_instructions` >>
  `MEM old (fn_insts fn)` by (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `w IN pointer_derived_vars fn {v}` by
    (mp_tac (Q.INST [`v` |-> `v:string`] inl_restore_fix_derived) >> simp[SUBSET_DEF]) >>
  `MEM (Var w) old.inst_operands` by metis_tac[fix_phi_inst_var_subset] >>
  `old.inst_opcode <> PHI` by metis_tac[inl_restore_window_phi_no_read] >>
  `fix_phi_inst (pred_labels fn src.bb_label) old = old` by simp[fix_phi_inst_non_phi] >>
  `old = EL r closing.bb_instructions \/ MEM old (inl_restore_interior opening j mids closing r)` by
    (qpat_x_assum `inl_restore_confined fn _ _ _ _ _` mp_tac >>
     simp[inl_restore_confined_def] >> metis_tac[]) >>
  PURE_REWRITE_TAC [GSYM inl_restore_fix_block_def] >>
  simp[inl_restore_fix_interior] >> metis_tac[]
QED

Theorem inl_restore_fix_setfmp_origin[local]:
  wf_function fn /\ MEM closing (fix_all_phis fn).fn_blocks /\
  r < LENGTH closing.bb_instructions /\ (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
  ?src. MEM src fn.fn_blocks /\ r < LENGTH src.bb_instructions /\
    (EL r src.bb_instructions).inst_opcode = SETFMP /\ closing = inl_restore_fix_block fn src
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels (fix_all_phis fn))` by metis_tac[fix_all_phis_wf, wf_function_def] >>
  `lookup_block closing.bb_label (fix_all_phis fn).fn_blocks = SOME closing` by
    metis_tac[fn_labels_def, venomExecProofsTheory.MEM_lookup_block] >>
  `get_instruction closing r = SOME (EL r closing.bb_instructions)` by simp[get_instruction_def] >>
  drule_all_then strip_assume_tac inl_restore_fix_lookup_point >>
  `MEM src fn.fn_blocks /\ r < LENGTH src.bb_instructions /\ EL r src.bb_instructions = old` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_member_label]) >>
  `closing = inl_restore_fix_block fn src` by
    fs[scfg_fix_all_phis_lookup, inl_restore_fix_block_def] >>
  qexists_tac `src` >> simp[] >>
  Cases_on `old.inst_opcode = PHI`
  >- (qpat_x_assum `old.inst_opcode = PHI ==> _` mp_tac >> simp[] >> strip_tac >>
      `!(ps:string list) i. i.inst_opcode = PHI ==> (fix_phi_inst ps i).inst_opcode <> SETFMP` by
        (rpt gen_tac >> strip_tac >> simp[fix_phi_inst_def, LET_THM] >>
         Cases_on `filter_phi_ops ps i.inst_operands` >> simp[] >>
         Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[]) >>
      metis_tac[]) >>
  metis_tac[]
QED

Theorem inl_restore_discipline_fix_all_phis:
  wf_function fn /\ ssa_form fn /\
  EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
     get_successors (LAST bb.bb_instructions)) fn.fn_blocks /\
  EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
     get_successors (LAST bb.bb_instructions)) (fix_all_phis fn).fn_blocks /\
  inl_restore_discipline fn ==>
  inl_restore_discipline (fix_all_phis fn)
Proof
  strip_tac >> simp[inl_restore_discipline_def] >> rpt strip_tac >>
  drule_all_then strip_assume_tac inl_restore_fix_setfmp_origin >>
  qpat_x_assum `inl_restore_discipline fn` (mp_tac o REWRITE_RULE [inl_restore_discipline_def]) >>
  disch_then (qspecl_then [`src`,`r`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `extend_restore_ok fn.fn_blocks opening j mids src r` >>
  `MEM opening fn.fn_blocks /\ j < LENGTH opening.bb_instructions /\
    (EL j opening.bb_instructions).inst_opcode = DALLOCA` by
    fs[extend_restore_ok_def, LET_THM] >>
  `EL j (inl_restore_fix_block fn opening).bb_instructions = EL j opening.bb_instructions` by
    (irule inl_restore_fix_block_nonphi >> simp[] >>
     metis_tac[venomExecProofsTheory.wf_function_bb_well_formed]) >>
  qexistsl_tac [`inl_restore_fix_block fn opening`,`j`,`MAP (inl_restore_fix_block fn) mids`,`v`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- metis_tac[inl_restore_fix_window]
  >- metis_tac[inl_restore_fix_confined] >>
  metis_tac[inl_restore_fix_redefined]
QED

Theorem inl_restore_discipline_cleanup_ssa[local]:
  scfg_static fn /\ ssa_form fn /\ inl_restore_discipline fn ==>
  inl_restore_discipline (fix_all_phis (remove_unreachable_blocks fn))
Proof
  strip_tac >>
  `wf_function fn` by metis_tac[scfg_static_wf] >>
  `EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
     get_successors (LAST bb.bb_instructions)) fn.fn_blocks` by simp[inl_restore_scfg_block_shape] >>
  `EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
     get_successors (LAST bb.bb_instructions)) (remove_unreachable_blocks fn).fn_blocks` by
    (fs[EVERY_MEM] >> metis_tac[remove_unreachable_blocks_member]) >>
  `EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
     get_successors (LAST bb.bb_instructions)) (fix_all_phis (remove_unreachable_blocks fn)).fn_blocks` by
    simp[inl_restore_scfg_block_shape, scfg_static_cleanup] >>
  irule inl_restore_discipline_fix_all_phis >>
  metis_tac[remove_unreachable_blocks_wf, remove_unreachable_blocks_ssa, inl_restore_discipline_remove_unreachable]
QED

Theorem inl_restore_discipline_round_ssa[local]:
  scfg_static fn /\ ssa_form fn /\ inl_restore_discipline fn ==>
  inl_restore_discipline (FST (simplify_cfg_round_with_labels fn))
Proof
  strip_tac >> Cases_on `fn_entry_label fn` >- simp[simplify_cfg_round_with_labels_def] >>
  qabbrev_tac `clean = fix_all_phis (remove_unreachable_blocks fn)` >>
  `scfg_normalized clean /\ inl_restore_discipline clean /\ ssa_form clean` by
    metis_tac[Abbr `clean`, scfg_normalized_cleanup, inl_restore_discipline_cleanup_ssa,
      fix_all_phis_ssa, remove_unreachable_blocks_ssa] >>
  `wf_function clean` by metis_tac[scfg_normalized_static, scfg_static_wf] >>
  Cases_on `collapse_dfs clean [] [] x` >> PairCases_on `r` >>
  `scfg_normalized q /\ inl_restore_discipline q` by
    metis_tac[scfg_collapse_normalized, inl_restore_collapse_dfs, pairTheory.FST] >>
  `ssa_form q` by
    (mp_tac (CONJUNCT1 collapse_ssa_joint) >>
     disch_then (qspecl_then [`clean`,`[]`,`[]`,`x`] mp_tac) >> simp[]) >>
  `subst_block_labels_fn r0 q = q` by metis_tac[scfg_collapse_subst_identity, wf_function_def] >>
  `inl_restore_discipline (fix_all_phis (remove_unreachable_blocks q))` by
    metis_tac[scfg_normalized_static, inl_restore_discipline_cleanup_ssa] >>
  Cases_on `r0 = []` >>
  simp[simplify_cfg_round_with_labels_def, GSYM (Abbr `clean`)]
QED

Theorem inl_restore_discipline_simplify_cfg_ssa:
  scfg_static fn /\ wf_ssa fn /\ inl_restore_discipline fn ==>
  inl_restore_discipline (simplify_cfg_fn fn)
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `\f. ssa_form f /\ inl_restore_discipline f`]
    inl_restore_iter_from_round) >>
  BETA_TAC >> impl_tac
  >- metis_tac[inl_restore_discipline_round_ssa, simplify_cfg_round_ssa, simplify_cfg_round_def, scfg_static_wf] >>
  disch_then (qspecl_then [`LENGTH fn.fn_blocks`, `fn`] mp_tac) >>
  fs[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def, wf_ssa_def]
QED
