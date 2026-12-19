(* Block-local allocation windows in the runtime compiler's emitted code. *)
Theory runtimePeakMemoryCode
Ancestors
  loweringShapeDefs loweringShapeRules loweringStateRelDefs stmtLowering
  runtimePeakMemorySourceGate compileEnv context venomInst exprLoweringProps
  builtinSystem builtinCreate builtinSimple dallocaCalldata dallocaCreateCopy
  dallocaCreateGeometry loweringBudgetAccountCodes
  emitHelper emitHelperProps exprSimRawCallCalldata loweringBudgetDallocaWindows
  loweringPackageInsts vyperCompiler
  lowerDloadPtrRawReachable venomExecProofs
  extendRestoreDecodeCopy extendRestoreWindowFrame extendRestoreEmitOutputs extendRestoreGeometry
  extendRestoreCopyAssignment
  compilerInstructionSuffix loweringShapeProps[qualified]
  functionInlinerRestoreContract venomWfProps
  venomExecSemantics venomState extCallOracle words list rich_list arithmetic pred_set

Definition dalloca_windows_def:
  dalloca_windows window insts <=>
    !j. j < LENGTH insts /\ (EL j insts).inst_opcode = DALLOCA ==>
      ?prefix chunk suffix k.
        insts = prefix ++ chunk ++ suffix /\
        j = LENGTH prefix + k /\ k < LENGTH chunk /\ window chunk k
End

Definition dalloca_region_at_def:
  dalloca_region_at window bbs bb j <=>
    (?prefix chunk suffix k.
       bb.bb_instructions = prefix ++ chunk ++ suffix /\
       j = LENGTH prefix + k /\ k < LENGTH chunk /\ window chunk k) \/
    (?mids bk r. extend_restore_ok bbs bb j mids bk r)
End

Definition function_dalloca_windows_def:
  function_dalloca_windows window fn <=>
    (!bb j. MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
        (EL j bb.bb_instructions).inst_opcode = DALLOCA ==>
      dalloca_region_at window fn.fn_blocks bb j) /\
    (!bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
        (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 a mids. extend_restore_ok fn.fn_blocks b0 a mids bk r)
End

Theorem function_dalloca_windows_order_abi_encode_blocks:
  function_dalloca_windows window (func with fn_blocks := blocks) /\
  func.fn_blocks = order_abi_encode_blocks blocks ==>
  function_dalloca_windows window func
Proof
  strip_tac >> fs[function_dalloca_windows_def, dalloca_region_at_def,
    loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM,
    order_abi_encode_blocks_mem, order_abi_encode_blocks_entry]
QED

(* Statement compilation certifies newly emitted instructions. A later
   compilation step may keep the witnesses by using only its enclosing
   loop targets and labels fresh at that step. *)
Definition emits_dalloca_regions_def:
  emits_dalloca_regions window ce lc m <=>
    !st x st'. compile_state_ok st /\ m st = (x,st') /\
      EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
        (extend_window_targets i)) (state_insts st) /\
      (!lbl. ce.ce_ctor_exit_label = SOME lbl ==>
        lbl NOTIN compiler_labels_future st.cs_next_label) /\
      (case lc of NoLoop => T
       | InLoop brk cont =>
           brk NOTIN compiler_labels_future st.cs_next_label /\
           cont NOTIN compiler_labels_future st.cs_next_label) ==>
    (!bb j. MEM bb (all_blocks st') /\ j < LENGTH bb.bb_instructions /\
        (~MEM bb (all_blocks st) /\
         (bb.bb_label = st.cs_current_bb ==> LENGTH st.cs_current_insts <= j)) /\
        (EL j bb.bb_instructions).inst_opcode = DALLOCA ==>
      (?prefix chunk suffix k.
         bb.bb_instructions = prefix ++ chunk ++ suffix /\
         j = LENGTH prefix + k /\ k < LENGTH chunk /\ window chunk k) \/
      (?mids bk r. extend_restore_ok (all_blocks st') bb j mids bk r /\
        (bb <> bk ==>
          EVERY (\b. b.bb_label IN
            compiler_labels_future st.cs_next_label) (bk::mids) /\
          EVERY (\b. MEM b st'.cs_blocks) (bb::mids)))) /\
    (!bk r. MEM bk (all_blocks st') /\ r < LENGTH bk.bb_instructions /\
        (~MEM bk (all_blocks st) /\
         (bk.bb_label = st.cs_current_bb ==> LENGTH st.cs_current_insts <= r)) /\
        (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 a mids. extend_restore_ok (all_blocks st') b0 a mids bk r /\
        (b0.bb_label = st.cs_current_bb /\ LENGTH st.cs_current_insts <= a \/
         b0.bb_label IN compiler_labels_future st.cs_next_label) /\
        (b0 <> bk ==>
          EVERY (\b. b.bb_label IN
            compiler_labels_future st.cs_next_label) (bk::mids) /\
          EVERY (\b. MEM b st'.cs_blocks) (b0::mids)))
End

(* K permits pre-existing targets such as reserved loop/scaffold labels.
   The counter slice bounds both new block labels and new successor uses;
   it does not assert that a successor's destination is already bound. *)
Definition peak_emit_step_def:
  peak_emit_step allowed st st' <=>
    cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
    compile_state_ok st' /\
    EVERY (\lbl. lbl IN allowed UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st') /\
    EVERY (\i. EVERY (\lbl. lbl IN allowed UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (get_successors i))
      (added_insts st st')
End

(* A modified current block can be new as a record without all of its
   instructions being new. Track the position as well as the block. *)
Definition peak_new_position_def:
  peak_new_position st st' bb j <=>
    MEM bb (all_blocks st') /\ j < LENGTH bb.bb_instructions /\
    ~MEM bb (all_blocks st) /\
    (bb.bb_label = st.cs_current_bb ==> LENGTH st.cs_current_insts <= j)
End

Definition peak_region_step_def:
  peak_region_step window allowed st st' <=>
    peak_emit_step allowed st st' /\
    ((EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
        (extend_window_targets i)) (state_insts st) /\
      (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future st.cs_next_label)) ==>
     (!bb j. peak_new_position st st' bb j /\
         (EL j bb.bb_instructions).inst_opcode = DALLOCA ==>
       (?prefix chunk suffix k.
          bb.bb_instructions = prefix ++ chunk ++ suffix /\
          j = LENGTH prefix + k /\ k < LENGTH chunk /\ window chunk k) \/
       (?mids bk r. extend_restore_ok (all_blocks st') bb j mids bk r /\
         (bb <> bk ==>
           EVERY (\b. b.bb_label IN
             compiler_labels_future st.cs_next_label) (bk::mids) /\
           EVERY (\b. MEM b st'.cs_blocks) (bb::mids)))) /\
     (!bk r. peak_new_position st st' bk r /\
         (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
       ?b0 a mids. extend_restore_ok (all_blocks st') b0 a mids bk r /\
         (b0.bb_label = st.cs_current_bb /\ LENGTH st.cs_current_insts <= a \/
          b0.bb_label IN compiler_labels_future st.cs_next_label) /\
         (b0 <> bk ==>
           EVERY (\b. b.bb_label IN
             compiler_labels_future st.cs_next_label) (bk::mids) /\
           EVERY (\b. MEM b st'.cs_blocks) (b0::mids))))
End

(* Closed copy code binds its own destinations, rather than merely
   reserving them in the consumed slice of the label counter. *)
Definition peak_copy_step_def:
  peak_copy_step st st' <=>
    peak_emit_step {} st st' /\ st.cs_next_var <= st'.cs_next_var /\
    EVERY (\i.
      ~MEM i.inst_opcode
        [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
         INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI] /\
      EVERY (\v. ?n. st.cs_next_var <= n /\ v = STRING #"%" (toString n))
        i.inst_outputs /\
      EVERY (\lbl. lbl IN set (added_labels st st')) (get_successors i))
      (added_insts st st') /\
    EVERY (\i. ~MEM i.inst_opcode [JMP; JNZ; DJMP])
      (if st'.cs_current_bb = st.cs_current_bb then
         DROP (LENGTH st.cs_current_insts) st'.cs_current_insts
       else st'.cs_current_insts)
End

Theorem peak_added_labels_append:
  cs_extends a b /\ cs_extends b c ==>
  added_labels a c = added_labels a b ++ added_labels b c
Proof
  strip_tac >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `MAP (\bb. bb.bb_label) (all_blocks c) =
   MAP (\bb. bb.bb_label) (all_blocks b) ++ added_labels b c` by
    simp[block_labels_cs_extends] >>
  `MAP (\bb. bb.bb_label) (all_blocks b) =
   MAP (\bb. bb.bb_label) (all_blocks a) ++ added_labels a b` by
    simp[block_labels_cs_extends] >>
  `MAP (\bb. bb.bb_label) (all_blocks c) =
   MAP (\bb. bb.bb_label) (all_blocks a) ++ added_labels a c` by
    simp[block_labels_cs_extends] >>
  gvs[APPEND_ASSOC]
QED

Theorem peak_emit_slice_subsets[local]:
  lo <= mid /\ mid <= hi ==>
  (allowed UNION (compiler_labels_future lo DIFF compiler_labels_future mid))
    SUBSET (allowed UNION (compiler_labels_future lo DIFF compiler_labels_future hi)) /\
  (allowed UNION (compiler_labels_future mid DIFF compiler_labels_future hi))
    SUBSET (allowed UNION (compiler_labels_future lo DIFF compiler_labels_future hi))
Proof
  strip_tac >>
  imp_res_tac compiler_labels_future_antimono >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_emit_step_compose[local]:
  peak_emit_step allowed a b /\ peak_emit_step allowed b c ==> peak_emit_step allowed a c
Proof
  simp[peak_emit_step_def] >> strip_tac >>
  drule_all compilerInstructionSuffixTheory.added_insts_append >> disch_then SUBST1_TAC >>
  drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `a.cs_next_label <= c.cs_next_label` by decide_tac >>
  drule_all peak_emit_slice_subsets >>
  disch_then (qspec_then `allowed` strip_assume_tac) >>
  simp[EVERY_APPEND] >>
  fs[SUBSET_DEF, EVERY_MEM] >> metis_tac[]
QED

Theorem peak_emit_step_refl[local]:
  compile_state_ok st ==> peak_emit_step allowed st st
Proof
  simp[peak_emit_step_def, cs_extends_refl, added_insts_def, added_labels_def,
       GSYM MAP_DROP]
QED

Theorem peak_region_interfaces_refl[local]:
  compile_state_ok st ==>
  (!bb j. ~peak_new_position st st bb j) /\
  peak_region_step window allowed st st /\ peak_copy_step st st
Proof
  strip_tac >>
  `!bb j. ~peak_new_position st st bb j` by metis_tac[peak_new_position_def] >>
  simp[peak_region_step_def, peak_copy_step_def, peak_emit_step_refl,
       added_insts_def]
QED

Theorem peak_emit_step_return[local]:
  compile_state_ok st ==> peak_emit_step allowed st (SND (comp_return x st))
Proof
  simp[comp_return_def, peak_emit_step_refl]
QED

Theorem peak_added_labels_from_stream[local]:
  MAP (\bb. bb.bb_label) (all_blocks b) =
  MAP (\bb. bb.bb_label) (all_blocks a) ++ ls ==>
  added_labels a b = ls
Proof
  simp[added_labels_def] >> strip_tac >>
  metis_tac[LENGTH_MAP, DROP_LENGTH_APPEND]
QED

Theorem peak_emit_step_emit[local]:
  compile_state_ok st /\ EVERY (\lbl. lbl IN allowed) (get_successors i) ==>
  peak_emit_step allowed st (SND (emit i st))
Proof
  strip_tac >> qabbrev_tac `b = SND (emit i st)` >>
  `state_insts b = state_insts st ++ [i]` by
    simp[Abbr `b`, emit_def, state_insts_def, all_blocks_def, MAP_APPEND,
         FLAT_APPEND, APPEND_ASSOC] >>
  `added_labels st b = []` by
    (irule peak_added_labels_from_stream >>
     simp[Abbr `b`, emit_def, all_blocks_def, MAP_APPEND]) >>
  `added_insts st b = [i]` by simp[added_insts_def, DROP_LENGTH_APPEND] >>
  `cs_extends st b` by simp[Abbr `b`, emit_def, cs_extends_same_block] >>
  `compile_state_ok b /\ b.cs_next_label = st.cs_next_label` by
    fs[Abbr `b`, emit_def, compile_state_ok_def, bound_labels_def] >>
  simp[peak_emit_step_def]
QED

Theorem peak_emit_step_unchanged_code[local]:
  b.cs_blocks = a.cs_blocks /\ b.cs_current_bb = a.cs_current_bb /\
  b.cs_current_insts = a.cs_current_insts /\
  a.cs_next_label <= b.cs_next_label /\ compile_state_ok b ==>
  peak_emit_step allowed a b
Proof
  strip_tac >> `all_blocks b = all_blocks a` by simp[all_blocks_def] >>
  simp[peak_emit_step_def, cs_extends_same_block, added_insts_def,
       added_labels_def, state_insts_def, GSYM MAP_DROP]
QED

Theorem peak_emit_step_fresh_var[local]:
  compile_state_ok st ==> peak_emit_step allowed st (SND (fresh_var st))
Proof
  strip_tac >> irule peak_emit_step_unchanged_code >>
  fs[fresh_var_def, compile_state_ok_def, bound_labels_def]
QED

Theorem peak_emit_step_fresh_id[local]:
  compile_state_ok st ==> peak_emit_step allowed st (SND (fresh_id st))
Proof
  strip_tac >> irule peak_emit_step_unchanged_code >>
  fs[fresh_id_def, compile_state_ok_def, bound_labels_def]
QED

Theorem peak_emit_step_fresh_label[local]:
  compile_state_ok st /\ fresh_label suffix st = (lbl,st') ==>
  peak_emit_step allowed st st' /\ label_external st' lbl /\
  lbl IN compiler_labels_future st.cs_next_label DIFF
         compiler_labels_future st'.cs_next_label
Proof
  strip_tac >> drule_all fresh_label_produces_external >> strip_tac >>
  simp[fresh_label_output_in_future] >>
  irule peak_emit_step_unchanged_code >> simp[] >>
  gvs[fresh_label_def]
QED

Theorem peak_new_block_stream[local]:
  !lbl st. all_blocks (SND (new_block lbl st)) = all_blocks st ++
    [<|bb_label := lbl; bb_instructions := []|>]
Proof
  simp[new_block_def, all_blocks_def, APPEND_ASSOC]
QED

Theorem peak_emit_step_new_block[local]:
  compile_state_ok st /\ label_external st lbl /\ lbl IN allowed /\
  new_block lbl st = (old,st') ==> peak_emit_step allowed st st'
Proof
  strip_tac >> drule_all compile_state_ok_new_block >> strip_tac >>
  drule cs_extends_new_block >> strip_tac >>
  `all_blocks st' = all_blocks st ++
     [<|bb_label := lbl; bb_instructions := []|>]` by
    (qspecl_then [`lbl`, `st`] mp_tac peak_new_block_stream >> simp[]) >>
  `added_labels st st' = [lbl]` by
    (irule peak_added_labels_from_stream >> simp[MAP_APPEND]) >>
  `state_insts st' = state_insts st` by simp[state_insts_def, MAP_APPEND, FLAT_APPEND] >>
  simp[peak_emit_step_def, added_insts_def]
QED

Theorem peak_emit_step_mono[local]:
  allowed SUBSET more /\ peak_emit_step allowed a b ==>
  peak_emit_step more a b
Proof
  simp[peak_emit_step_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_emit_step_discharge[local]:
  extra SUBSET (compiler_labels_future a.cs_next_label DIFF
                 compiler_labels_future b.cs_next_label) /\
  peak_emit_step (allowed UNION extra) a b ==> peak_emit_step allowed a b
Proof
  simp[peak_emit_step_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_emit_step_bind[local]:
  peak_emit_step allowed st (SND (m st)) /\
  (!x s. compile_state_ok s ==> peak_emit_step allowed s (SND (f x s))) ==>
  peak_emit_step allowed st (SND (comp_bind m f st))
Proof
  Cases_on `m st` >> simp[comp_bind_def] >> strip_tac >>
  irule peak_emit_step_compose >> goal_assum drule >>
  first_x_assum irule >> fs[peak_emit_step_def]
QED

Theorem peak_emit_step_ignore_bind[local]:
  peak_emit_step allowed st (SND (m st)) /\
  (!s. compile_state_ok s ==> peak_emit_step allowed s (SND (n s))) ==>
  peak_emit_step allowed st (SND (comp_ignore_bind m n st))
Proof
  simp[comp_ignore_bind_def, peak_emit_step_bind]
QED

Theorem peak_emit_step_emit_helpers[local]:
  compile_state_ok st /\
  EVERY (\lbl. lbl IN allowed) (get_successors (mk_inst 0 opc ops [])) ==>
  peak_emit_step allowed st (SND (emit_op opc ops st)) /\
  peak_emit_step allowed st (SND (emit_void opc ops st)) /\
  peak_emit_step allowed st (SND (emit_inst opc ops outs st))
Proof
  strip_tac >> rewrite_tac[emit_op_def, emit_void_def, emit_inst_def] >>
  rpt (FIRST [
    conj_tac, gen_tac, disch_tac,
    irule peak_emit_step_bind, irule peak_emit_step_ignore_bind,
    CHANGED_TAC (simp[peak_emit_step_fresh_id, peak_emit_step_fresh_var,
                      peak_emit_step_return]),
    irule peak_emit_step_emit >> fs[get_successors_def, mk_inst_def]])
QED

(* Basic positional facts for appending to the block stream. *)
Theorem peak_finished_blocks_extend[local]:
  cs_extends a b /\ MEM bb a.cs_blocks ==> MEM bb b.cs_blocks
Proof
  simp[cs_extends_def] >> metis_tac[MEM_APPEND]
QED

Theorem peak_block_labels_distinct[local]:
  compile_state_ok st ==> ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st))
Proof
  simp[compile_state_ok_def, all_blocks_def, MAP_APPEND, MAP_REVERSE,
       ALL_DISTINCT_APPEND]
QED

Theorem peak_blocks_same_label[local]:
  compile_state_ok st /\ MEM bb (all_blocks st) /\ MEM bb' (all_blocks st) /\
  bb.bb_label = bb'.bb_label ==> bb = bb'
Proof
  strip_tac >> drule peak_block_labels_distinct >> strip_tac >>
  fs[EL_ALL_DISTINCT_EL_EQ, MEM_EL] >>
  first_x_assum (qspecl_then [`n`, `n'`] mp_tac) >> simp[EL_MAP] >> gvs[]
QED

Theorem peak_bound_block_not_future[local]:
  compile_state_ok st /\ MEM bb (all_blocks st) ==>
  bb.bb_label NOTIN compiler_labels_future st.cs_next_label
Proof
  simp[compile_state_ok_def, all_blocks_def, bound_labels_def, DISJOINT_ALT,
       MEM_MAP] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem peak_extend_current[local]:
  cs_extends a b ==>
  ?bb ext. MEM bb (all_blocks b) /\ bb.bb_label = a.cs_current_bb /\
           bb.bb_instructions = a.cs_current_insts ++ ext
Proof
  strip_tac >> drule cs_extends_block_stream >> strip_tac >>
  qexistsl_tac [`<|bb_label := a.cs_current_bb;
                    bb_instructions := a.cs_current_insts ++ insts|>`, `insts`] >> simp[]
QED

Theorem peak_position_old_block[local]:
  cs_extends a b /\ compile_state_ok b /\ MEM bb (all_blocks b) /\
  bb.bb_label <> a.cs_current_bb /\ ~MEM bb a.cs_blocks ==>
  MEM bb.bb_label (added_labels a b)
Proof
  strip_tac >> drule cs_extends_block_stream >> strip_tac >>
  `MEM bb tail` by (fs[] >> gvs[]) >>
  `added_labels a b = MAP (\b. b.bb_label) tail` by
    (irule peak_added_labels_from_stream >> simp[all_blocks_def, MAP_APPEND]) >>
  simp[MEM_MAP] >> metis_tac[]
QED

Theorem peak_new_position_intro[local]:
  MEM bb (all_blocks b) /\ j < LENGTH bb.bb_instructions /\
  ~MEM bb a.cs_blocks /\
  (bb.bb_label = a.cs_current_bb ==> LENGTH a.cs_current_insts <= j) ==>
  peak_new_position a b bb j
Proof
  simp[peak_new_position_def, all_blocks_def] >> rw[] >> strip_tac >>
  gvs[] >> decide_tac
QED

Theorem peak_new_position_data[local]:
  peak_new_position a b bb j ==>
  MEM bb (all_blocks b) /\ j < LENGTH bb.bb_instructions /\
  ~MEM bb a.cs_blocks /\
  (bb.bb_label = a.cs_current_bb ==> LENGTH a.cs_current_insts <= j)
Proof
  simp[peak_new_position_def, all_blocks_def]
QED

Theorem peak_new_position_added[local]:
  cs_extends a b /\ compile_state_ok b /\ peak_new_position a b bb j ==>
  MEM (EL j bb.bb_instructions) (added_insts a b)
Proof
  strip_tac >> drule cs_extends_block_stream >> strip_tac >>
  drule peak_new_position_data >> strip_tac >>
  `bb = <|bb_label := a.cs_current_bb;
          bb_instructions := a.cs_current_insts ++ insts|> \/ MEM bb tail` by
    (qpat_x_assum `MEM bb (all_blocks b)` mp_tac >> simp[])
  >- (gvs[EL_APPEND_EQN] >> disj1_tac >> irule EL_MEM >> decide_tac) >>
  simp[] >> disj2_tac >> simp[MEM_FLAT, MEM_MAP] >> metis_tac[EL_MEM]
QED

Theorem peak_finished_block_in_stream[local]:
  MEM bb st.cs_blocks ==> MEM bb (all_blocks st)
Proof
  simp[all_blocks_def]
QED

Theorem peak_block_extension[local]:
  cs_extends b c /\ MEM old (all_blocks b) ==>
  ?new ext. MEM new (all_blocks c) /\ new.bb_label = old.bb_label /\
            new.bb_instructions = old.bb_instructions ++ ext
Proof
  strip_tac >> qpat_x_assum `MEM old (all_blocks b)` mp_tac >>
  simp[all_blocks_def, SimpLHS] >> strip_tac
  >- (qexistsl_tac [`old`, `[]`] >> simp[] >> disj1_tac >>
      metis_tac[peak_finished_blocks_extend]) >>
  gvs[] >> drule peak_extend_current >> simp[all_blocks_def]
QED

Theorem peak_position_predecessor[local]:
  cs_extends b c /\ compile_state_ok c /\ MEM bb (all_blocks c) /\
  j < LENGTH bb.bb_instructions /\ ~peak_new_position b c bb j ==>
  ?old ext. MEM old (all_blocks b) /\ j < LENGTH old.bb_instructions /\
            bb.bb_label = old.bb_label /\
            bb.bb_instructions = old.bb_instructions ++ ext
Proof
  strip_tac >> Cases_on `MEM bb b.cs_blocks`
  >- (qexistsl_tac [`bb`, `[]`] >> simp[peak_finished_block_in_stream]) >>
  `bb.bb_label = b.cs_current_bb /\ j < LENGTH b.cs_current_insts` by
    (CCONTR_TAC >> fs[NOT_LESS] >> metis_tac[peak_new_position_intro]) >>
  drule peak_extend_current >> strip_tac >>
  `bb = bb'` by metis_tac[peak_blocks_same_label] >>
  qexistsl_tac [`<|bb_label := b.cs_current_bb;
                  bb_instructions := b.cs_current_insts|>`, `ext`] >>
  gvs[all_blocks_def]
QED

Theorem peak_new_position_lift_old[local]:
  cs_extends a b /\ cs_extends b c /\ compile_state_ok b /\
  peak_new_position a b old j /\ MEM new (all_blocks c) /\
  new.bb_label = old.bb_label /\ new.bb_instructions = old.bb_instructions ++ ext ==>
  peak_new_position a c new j
Proof
  strip_tac >> drule peak_new_position_data >> strip_tac >>
  irule peak_new_position_intro >> simp[] >> strip_tac >>
  `MEM new (all_blocks b)` by metis_tac[peak_finished_blocks_extend,
                                        peak_finished_block_in_stream] >>
  `new = old` by metis_tac[peak_blocks_same_label] >> gvs[]
QED

Theorem peak_new_position_lift_later[local]:
  cs_extends a b /\ cs_extends b c /\ compile_state_ok c /\
  peak_new_position b c bb j ==> peak_new_position a c bb j
Proof
  strip_tac >> drule peak_new_position_data >> strip_tac >>
  irule peak_new_position_intro >> simp[] >> conj_tac
  >- metis_tac[peak_finished_blocks_extend] >>
  strip_tac >>
  qpat_assum `cs_extends a b` (strip_assume_tac o MATCH_MP peak_extend_current) >>
  `~MEM bb' b.cs_blocks` by
    (strip_tac >> `MEM bb' (all_blocks c)` by
       metis_tac[peak_finished_blocks_extend, peak_finished_block_in_stream] >>
     `bb = bb'` by metis_tac[peak_blocks_same_label] >> gvs[]) >>
  `bb' = <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>` by
    fs[all_blocks_def] >>
  gvs[] >> decide_tac
QED

Theorem peak_new_position_split[local]:
  cs_extends a b /\ cs_extends b c /\ compile_state_ok c /\
  peak_new_position a c bb j /\ ~peak_new_position b c bb j ==>
  ?old ext. peak_new_position a b old j /\ bb.bb_label = old.bb_label /\
            bb.bb_instructions = old.bb_instructions ++ ext /\
            EL j bb.bb_instructions = EL j old.bb_instructions
Proof
  strip_tac >> drule peak_new_position_data >> strip_tac >>
  drule_all peak_position_predecessor >> strip_tac >>
  `~MEM old a.cs_blocks` by
    (strip_tac >> `MEM old (all_blocks c)` by
       metis_tac[cs_extends_trans, peak_finished_blocks_extend, peak_finished_block_in_stream] >>
     `bb = old` by metis_tac[peak_blocks_same_label] >> gvs[]) >>
  qexistsl_tac [`old`, `ext`] >> simp[EL_APPEND_EQN] >>
  irule peak_new_position_intro >> simp[]
QED

(* The Extend guard tracks control-flow operands, not data operands of
   terminators. Every actual target is also counted by get_successors. *)
Theorem peak_window_target_successor[local]:
  MEM lbl (extend_window_targets i) ==> MEM lbl (get_successors i)
Proof
  Cases_on `i.inst_opcode` >>
  simp[loweringCallBudgetHistoryTheory.extend_window_targets_def] >>
  simp[get_successors_def, is_terminator_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[MEM_DROP_IMP]
QED

Theorem peak_window_targets_every[local]:
  EVERY (\i. EVERY P (get_successors i)) xs ==>
  EVERY (\i. EVERY P (extend_window_targets i)) xs
Proof
  simp[EVERY_MEM] >> metis_tac[peak_window_target_successor]
QED

Theorem peak_window_target_guard[local]:
  peak_emit_step allowed a b /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
        (extend_window_targets i)) (state_insts a) /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) ==>
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future b.cs_next_label)
        (extend_window_targets i)) (state_insts b) /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future b.cs_next_label)
Proof
  strip_tac >> fs[peak_emit_step_def] >>
  drule state_insts_cs_extends >> disch_then SUBST1_TAC >>
  drule compiler_labels_future_antimono >>
  simp[EVERY_MEM, SUBSET_DEF] >> fs[EVERY_MEM] >>
  metis_tac[peak_window_target_successor]
QED

Theorem peak_head_block_label[local]:
  cs_extends b c ==> (HD (all_blocks c)).bb_label = (HD (all_blocks b)).bb_label
Proof
  strip_tac >> drule cs_extends_block_stream >> strip_tac >>
  simp[all_blocks_def] >> Cases_on `REVERSE b.cs_blocks` >> simp[]
QED

Theorem peak_every_flat_map[local]:
  EVERY P (FLAT (MAP f xs)) <=> EVERY (\x. EVERY P (f x)) xs
Proof
  Induct_on `xs` >> simp[]
QED

Theorem peak_every_block_transport[local]:
  cs_extends b c /\
  ~MEM <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> excluded /\
  (!bb. MEM bb (all_blocks b) /\ ~MEM bb excluded ==> EVERY P bb.bb_instructions) /\
  EVERY P (added_insts b c) ==>
  !bb. MEM bb (all_blocks c) /\ ~MEM bb excluded ==> EVERY P bb.bb_instructions
Proof
  strip_tac >> drule cs_extends_block_stream >> strip_tac >>
  fs[peak_every_flat_map] >> rpt gen_tac >> strip_tac >> gvs[]
  >- metis_tac[peak_finished_block_in_stream]
  >- (first_x_assum (qspec_then `<|bb_label := b.cs_current_bb;
                                   bb_instructions := b.cs_current_insts|>` mp_tac) >>
      simp[all_blocks_def]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_extend_restore_same_append[local]:
  extend_restore_ok (all_blocks b) old a mids old r /\
  MEM new (all_blocks c) /\ new.bb_instructions = old.bb_instructions ++ ext ==>
  extend_restore_ok (all_blocks c) new a mids new r
Proof
  rw[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM] >>
  fs[EL_APPEND_EQN, DROP_APPEND, TAKE_APPEND1] >>
  `r - SUC a <= LENGTH old.bb_instructions - SUC a` by decide_tac >>
  gvs[TAKE_APPEND1]
QED

Theorem peak_extend_restore_cross_append[local]:
  extend_restore_ok (all_blocks b) b0 a mids bk r /\ b0 <> bk /\
  EVERY (\bb. MEM bb b.cs_blocks) (b0::mids) /\ cs_extends b c /\ compile_state_ok b /\
  MEM bk' (all_blocks c) /\ bk'.bb_label = bk.bb_label /\
  bk'.bb_instructions = bk.bb_instructions ++ ext /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN bk.bb_label INSERT set (MAP (\bb. bb.bb_label) mids))
                  (get_successors i)) (added_insts b c) ==>
  extend_restore_ok (all_blocks c) b0 a mids bk' r
Proof
  strip_tac >>
  `EVERY (\bb. MEM bb (all_blocks c)) (b0::mids)` by
    (fs[EVERY_MEM] >> metis_tac[peak_finished_blocks_extend, peak_finished_block_in_stream]) >>
  `EVERY (\i. EVERY (\lbl. lbl NOTIN bk.bb_label INSERT set (MAP (\bb. bb.bb_label) mids))
                  (extend_window_targets i)) (added_insts b c)` by
    metis_tac[peak_window_targets_every] >>
  `!bb. MEM bb (all_blocks b) /\ ~MEM bb (b0::mids) ==>
    EVERY (\i. EVERY (\lbl. lbl NOTIN bk.bb_label INSERT set (MAP (\bb. bb.bb_label) mids))
                  (extend_window_targets i)) bb.bb_instructions` by
    fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM] >>
  `~MEM <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>
        (b0::mids)` by
    (CCONTR_TAC >>
     `MEM <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>
        b.cs_blocks` by (fs[EVERY_MEM] >> metis_tac[]) >>
     fs[compile_state_ok_def, MEM_MAP] >>
     qpat_x_assum `!bb. b.cs_current_bb = bb.bb_label ==> _`
       (qspec_then `<|bb_label := b.cs_current_bb;
                     bb_instructions := b.cs_current_insts|>` mp_tac) >> simp[]) >>
  `!bb. MEM bb (all_blocks c) /\ ~MEM bb (b0::mids) ==>
    EVERY (\i. EVERY (\lbl. lbl NOTIN bk.bb_label INSERT set (MAP (\bb. bb.bb_label) mids))
                  (extend_window_targets i)) bb.bb_instructions` by
    (rpt strip_tac >> irule peak_every_block_transport >>
     qexistsl_tac [`b`, `c`, `b0::mids`] >> simp[]) >>
  `b0.bb_label <> bk.bb_label` by fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM] >>
  `b0 <> bk'` by metis_tac[] >>
  `~MEM (HD (all_blocks c)) (bk'::mids)` by
    (drule peak_head_block_label >> strip_tac >>
     `!x. MEM x (bk::mids) ==> MEM x (all_blocks b)` by
       (fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM, EVERY_MEM] >>
        metis_tac[]) >>
     `MEM (HD (all_blocks b)) (all_blocks b)` by
       (Cases_on `all_blocks b` >> fs[all_blocks_def]) >>
     `!x. MEM x (bk::mids) ==> (HD (all_blocks b)).bb_label <> x.bb_label` by
       (fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM] >>
        metis_tac[peak_blocks_same_label]) >>
     qpat_x_assum `!x. MEM x (bk::mids) ==> _` mp_tac >>
     simp[] >> strip_tac >> conj_tac >- (strip_tac >> gvs[]) >>
     strip_tac >> qpat_x_assum `!x. x = bk \/ MEM x mids ==> _`
       (qspec_then `HD (all_blocks c)` mp_tac) >> simp[]) >>
  fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM, EL_APPEND_EQN, TAKE_APPEND1] >>
  `r <= LENGTH bk.bb_instructions` by decide_tac >> simp[TAKE_APPEND1]
QED

Definition peak_restore_region_def:
  peak_restore_region st st' b0 a mids bk r <=>
    extend_restore_ok (all_blocks st') b0 a mids bk r /\
    (b0 <> bk ==>
      EVERY (\b. b.bb_label IN compiler_labels_future st.cs_next_label) (bk::mids) /\
      EVERY (\b. MEM b st'.cs_blocks) (b0::mids))
End

Definition peak_local_window_def:
  peak_local_window window bb j <=>
    ?prefix chunk suffix k.
      bb.bb_instructions = prefix ++ chunk ++ suffix /\
      j = LENGTH prefix + k /\ k < LENGTH chunk /\ window chunk k
End

(* During a label scope, a block may bind a label reserved by the caller
   of the substep. Keep this permission separate from the branch targets:
   it is discharged at reservation before the statement-level projection. *)
Definition peak_open_region_step_def:
  peak_open_region_step window allowed binds st st' <=>
    peak_emit_step allowed st st' /\
    EVERY (\lbl. lbl IN binds UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st') /\
    ((EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
        (extend_window_targets i)) (state_insts st) /\
      (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future st.cs_next_label)) ==>
     (!bb j. peak_new_position st st' bb j /\
         (EL j bb.bb_instructions).inst_opcode = DALLOCA ==>
       peak_local_window window bb j \/
       (?mids bk r. peak_restore_region st st' bb j mids bk r)) /\
     (!bk r. peak_new_position st st' bk r /\
         (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
       ?b0 a mids. peak_restore_region st st' b0 a mids bk r /\
                   peak_new_position st st' b0 a))
End

Theorem peak_local_window_append[local]:
  peak_local_window window old j /\ new.bb_instructions = old.bb_instructions ++ ext ==>
  peak_local_window window new j
Proof
  rw[peak_local_window_def] >> qexistsl_tac [`prefix`, `chunk`, `suffix ++ ext`, `k`] >>
  simp[APPEND_ASSOC]
QED

Theorem peak_restore_region_avoid[local]:
  peak_emit_step allowed b c /\ compile_state_ok b /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  EVERY (\bb. bb.bb_label IN compiler_labels_future a.cs_next_label) targets /\
  EVERY (\bb. MEM bb (all_blocks b)) targets ==>
  EVERY (\i. EVERY (\lbl. lbl NOTIN set (MAP (\bb. bb.bb_label) targets))
                  (get_successors i)) (added_insts b c)
Proof
  simp[peak_emit_step_def, EVERY_MEM, MEM_MAP] >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  CCONTR_TAC >> fs[] >>
  `bb.bb_label NOTIN compiler_labels_future b.cs_next_label` by
    metis_tac[peak_bound_block_not_future] >>
  metis_tac[]
QED

Theorem peak_restore_region_transport[local]:
  peak_restore_region a b b0 i mids bk j /\ compile_state_ok b /\
  peak_emit_step allowed b c /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) ==>
  ?b0' bk' p q.
    peak_restore_region a c b0' i mids bk' j /\
    MEM b0' (all_blocks c) /\ MEM bk' (all_blocks c) /\
    b0'.bb_label = b0.bb_label /\ bk'.bb_label = bk.bb_label /\
    b0'.bb_instructions = b0.bb_instructions ++ p /\
    bk'.bb_instructions = bk.bb_instructions ++ q
Proof
  strip_tac >> `cs_extends b c` by fs[peak_emit_step_def] >>
  `MEM b0 (all_blocks b) /\ MEM bk (all_blocks b) /\
   EVERY (\bb. MEM bb (all_blocks b)) mids` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  Cases_on `b0 = bk`
  >- (gvs[] >> drule_all peak_block_extension >> strip_tac >>
      qexistsl_tac [`new`, `new`, `ext`, `ext`] >> simp[peak_restore_region_def] >>
      irule peak_extend_restore_same_append >> metis_tac[peak_restore_region_def]) >>
  `MEM b0 b.cs_blocks /\ EVERY (\bb. MEM bb b.cs_blocks) mids /\
   bk.bb_label IN compiler_labels_future a.cs_next_label /\
   EVERY (\bb. bb.bb_label IN compiler_labels_future a.cs_next_label) mids` by
    fs[peak_restore_region_def] >>
  drule_all peak_block_extension >> strip_tac >>
  `MEM b0 (all_blocks c) /\ EVERY (\bb. MEM bb c.cs_blocks) (b0::mids)` by
    (fs[EVERY_MEM] >> metis_tac[peak_finished_blocks_extend, peak_finished_block_in_stream]) >>
  `EVERY (\i. EVERY (\lbl. lbl NOTIN set (MAP (\bb. bb.bb_label) (bk::mids)))
                  (get_successors i)) (added_insts b c)` by
    (irule peak_restore_region_avoid >> simp[] >> qexistsl_tac [`a`, `allowed`] >> simp[]) >>
  qexistsl_tac [`b0`, `new`, `[]`, `ext`] >> simp[peak_restore_region_def] >>
  irule peak_extend_restore_cross_append >> simp[] >>
  qexistsl_tac [`b`, `bk`, `ext`] >> fs[peak_restore_region_def]
QED

Theorem peak_restore_region_weaken_input[local]:
  peak_restore_region b c b0 i mids bk j /\ a.cs_next_label <= b.cs_next_label ==>
  peak_restore_region a c b0 i mids bk j
Proof
  rw[peak_restore_region_def, EVERY_MEM] >>
  imp_res_tac compiler_labels_future_antimono >> fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_open_region_step_labels_compose[local]:
  cs_extends a b /\ cs_extends b c /\
  a.cs_next_label <= b.cs_next_label /\ b.cs_next_label <= c.cs_next_label /\
  EVERY (\lbl. lbl IN binds UNION (compiler_labels_future a.cs_next_label DIFF
       compiler_labels_future b.cs_next_label)) (added_labels a b) /\
  EVERY (\lbl. lbl IN binds UNION (compiler_labels_future b.cs_next_label DIFF
       compiler_labels_future c.cs_next_label)) (added_labels b c) ==>
  EVERY (\lbl. lbl IN binds UNION (compiler_labels_future a.cs_next_label DIFF
       compiler_labels_future c.cs_next_label)) (added_labels a c)
Proof
  strip_tac >> drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
  drule_all peak_emit_slice_subsets >> disch_then (qspec_then `binds` strip_assume_tac) >>
  fs[SUBSET_DEF, EVERY_MEM] >> simp[MEM_APPEND] >> metis_tac[]
QED

Theorem peak_region_step_compose[local]:
  peak_open_region_step window allowed binds a b /\ peak_open_region_step window allowed binds b c ==>
  peak_open_region_step window allowed binds a c
Proof
  strip_tac >>
  `peak_emit_step allowed a b /\ peak_emit_step allowed b c` by fs[peak_open_region_step_def] >>
  `cs_extends a b /\ cs_extends b c /\ compile_state_ok b /\ compile_state_ok c /\
   a.cs_next_label <= b.cs_next_label /\ b.cs_next_label <= c.cs_next_label` by
    fs[peak_emit_step_def] >>
  pure_rewrite_tac[peak_open_region_step_def] >>
  conj_tac >- metis_tac[peak_emit_step_compose] >>
  conj_tac >- (irule peak_open_region_step_labels_compose >> qexists_tac `b` >>
               fs[peak_open_region_step_def]) >>
  strip_tac >> drule_all peak_window_target_guard >> strip_tac >>
  fs[peak_open_region_step_def] >>
  (* For either opcode, distinguish a new position at the last step from
     a position inherited from its predecessor block. *)
  conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `peak_new_position b c bb j`
      >- (qpat_x_assum `!x i. peak_new_position b c x i /\
                           (EL i x.bb_instructions).inst_opcode = DALLOCA ==> _`
            (qspecl_then [`bb`, `j`] mp_tac) >> simp[] >>
          metis_tac[peak_restore_region_weaken_input]) >>
      drule_all peak_new_position_split >> strip_tac >>
      `(EL j old.bb_instructions).inst_opcode = DALLOCA` by metis_tac[] >>
      qpat_x_assum `!x i. peak_new_position a b x i /\
                       (EL i x.bb_instructions).inst_opcode = DALLOCA ==> _`
        (qspecl_then [`old`, `j`] mp_tac) >> simp[] >> strip_tac
      >- (disj1_tac >> irule peak_local_window_append >>
          qexistsl_tac [`ext`, `old`] >> simp[]) >>
      drule_all peak_restore_region_transport >> strip_tac >>
      `bb = b0'` by metis_tac[peak_new_position_data, peak_blocks_same_label] >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >> Cases_on `peak_new_position b c bk r`
  >- (qpat_x_assum `!x i. peak_new_position b c x i /\
                       (EL i x.bb_instructions).inst_opcode = SETFMP ==> _`
        (qspecl_then [`bk`, `r`] mp_tac) >> simp[] >> strip_tac >>
      qexistsl_tac [`b0`, `a'`, `mids`] >>
      metis_tac[peak_restore_region_weaken_input, peak_new_position_lift_later]) >>
  drule_all peak_new_position_split >> strip_tac >>
  `(EL r old.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
  qpat_x_assum `!x i. peak_new_position a b x i /\
                   (EL i x.bb_instructions).inst_opcode = SETFMP ==> _`
    (qspecl_then [`old`, `r`] mp_tac) >> simp[] >> strip_tac >>
  drule_all peak_restore_region_transport >> strip_tac >>
  `bk = bk'` by metis_tac[peak_new_position_data, peak_blocks_same_label] >>
  qexistsl_tac [`b0'`, `a'`, `mids`] >> gvs[] >>
  metis_tac[peak_new_position_lift_old]
QED

Theorem peak_region_step_open[local]:
  compile_state_ok a /\ peak_region_step window allowed a b /\
  EVERY (\lbl. lbl IN binds UNION (compiler_labels_future a.cs_next_label DIFF
       compiler_labels_future b.cs_next_label)) (added_labels a b) ==>
  peak_open_region_step window allowed binds a b
Proof
  rw[peak_open_region_step_def, peak_region_step_def, peak_local_window_def,
     peak_restore_region_def] >> gvs[] >>
  qpat_x_assum `!x i. peak_new_position a b x i /\
                   (EL i x.bb_instructions).inst_opcode = SETFMP ==> _`
    (qspecl_then [`bk`, `r`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`b0`, `a'`, `mids`] >> simp[] >>
  `MEM b0 (all_blocks b) /\ a' < LENGTH b0.bb_instructions` by
    fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  irule peak_new_position_intro >> simp[]
  >- (fs[compile_state_ok_def, MEM_MAP] >> metis_tac[]) >>
  `a.cs_current_bb NOTIN compiler_labels_future a.cs_next_label` by
    fs[compile_state_ok_def, bound_labels_def, DISJOINT_ALT] >>
  metis_tac[peak_bound_block_not_future, peak_finished_block_in_stream]
QED

Theorem peak_region_step_open_empty:
  compile_state_ok a /\ peak_region_step window {} a b ==>
  peak_open_region_step window {} {} a b
Proof
  strip_tac >> irule peak_region_step_open >>
  fs[peak_region_step_def, peak_emit_step_def]
QED

Theorem peak_region_step_close[local]:
  peak_open_region_step window allowed {} a b ==> peak_region_step window allowed a b
Proof
  rw[peak_open_region_step_def, peak_region_step_def, peak_local_window_def,
     peak_restore_region_def] >> gvs[] >>
  qpat_x_assum `!x i. peak_new_position a b x i /\
                   (EL i x.bb_instructions).inst_opcode = SETFMP ==> _`
    (qspecl_then [`bk`, `r`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`b0`, `a'`, `mids`] >> simp[] >>
  drule peak_new_position_data >> strip_tac >>
  Cases_on `b0.bb_label = a.cs_current_bb` >> simp[] >>
  `MEM b0.bb_label (added_labels a b)` by
    (irule peak_position_old_block >> fs[peak_emit_step_def]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_region_step_no_critical[local]:
  peak_emit_step allowed a b /\
  EVERY (\lbl. lbl IN binds UNION (compiler_labels_future a.cs_next_label DIFF
       compiler_labels_future b.cs_next_label)) (added_labels a b) /\
  EVERY (\i. i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP) (added_insts a b) ==>
  peak_open_region_step window allowed binds a b
Proof
  rw[peak_open_region_step_def] >>
  `cs_extends a b /\ compile_state_ok b` by fs[peak_emit_step_def] >>
  drule_all peak_new_position_added >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_region_step_no_code[local]:
  peak_emit_step allowed a b /\ all_blocks b = all_blocks a ==>
  peak_open_region_step window allowed binds a b
Proof
  strip_tac >> irule peak_region_step_no_critical >>
  simp[added_labels_def, GSYM MAP_DROP, added_insts_def, state_insts_def]
QED

Theorem peak_region_step_refl[local]:
  compile_state_ok st ==> peak_open_region_step window allowed binds st st
Proof
  simp[peak_region_step_no_code, peak_emit_step_refl]
QED

Theorem peak_region_step_emit[local]:
  compile_state_ok st /\ EVERY (\lbl. lbl IN allowed) (get_successors i) /\
  i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP ==>
  peak_open_region_step window allowed binds st (SND (emit i st))
Proof
  strip_tac >> irule peak_region_step_no_critical >> simp[peak_emit_step_emit] >>
  `MAP (\bb. bb.bb_label) (all_blocks (SND (emit i st))) =
   MAP (\bb. bb.bb_label) (all_blocks st) ++ []` by
    simp[all_blocks_def, emit_def, MAP_APPEND] >>
  drule peak_added_labels_from_stream >> strip_tac >>
  `state_insts (SND (emit i st)) = state_insts st ++ [i]` by
    simp[state_insts_def, all_blocks_def, emit_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  simp[added_insts_def, DROP_LENGTH_APPEND]
QED

Theorem peak_region_step_new_block[local]:
  compile_state_ok st /\ label_external st lbl /\ lbl IN allowed /\ lbl IN binds /\
  new_block lbl st = (old,st') ==> peak_open_region_step window allowed binds st st'
Proof
  strip_tac >>
  `peak_emit_step allowed st st'` by metis_tac[peak_emit_step_new_block] >>
  irule peak_region_step_no_critical >>
  `all_blocks st' = all_blocks st ++
     [<|bb_label := lbl; bb_instructions := []|>]` by
    (qspecl_then [`lbl`, `st`] mp_tac peak_new_block_stream >> simp[]) >>
  `added_labels st st' = [lbl]` by
    (irule peak_added_labels_from_stream >> simp[MAP_APPEND]) >>
  simp[added_insts_def, state_insts_def, MAP_APPEND, FLAT_APPEND]
QED

Theorem peak_region_step_primitives[local]:
  (!st x. compile_state_ok st ==>
    peak_open_region_step window allowed binds st (SND (comp_return x st))) /\
  (!st. compile_state_ok st ==>
    peak_open_region_step window allowed binds st (SND (comp_get st))) /\
  (!st i. compile_state_ok st /\ EVERY (\lbl. lbl IN allowed) (get_successors i) /\
          i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP ==>
    peak_open_region_step window allowed binds st (SND (emit i st))) /\
  (!st. compile_state_ok st ==>
    peak_open_region_step window allowed binds st (SND (fresh_var st))) /\
  (!st. compile_state_ok st ==>
    peak_open_region_step window allowed binds st (SND (fresh_id st))) /\
  (!st suffix lbl st'. compile_state_ok st /\ fresh_label suffix st = (lbl,st') ==>
    peak_open_region_step window allowed binds st st' /\ label_external st' lbl /\
    lbl IN compiler_labels_future st.cs_next_label DIFF
           compiler_labels_future st'.cs_next_label) /\
  (!st lbl old st'. compile_state_ok st /\ label_external st lbl /\
    lbl IN allowed /\ lbl IN binds /\ new_block lbl st = (old,st') ==>
    peak_open_region_step window allowed binds st st')
Proof
  simp[comp_return_def, comp_get_def, peak_region_step_refl, peak_region_step_emit] >>
  conj_tac
  >- (rpt strip_tac >> irule peak_region_step_no_code >>
      simp[peak_emit_step_fresh_var, fresh_var_def, all_blocks_def]) >>
  conj_tac
  >- (rpt strip_tac >> irule peak_region_step_no_code >>
      simp[peak_emit_step_fresh_id, fresh_id_def, all_blocks_def]) >>
  conj_tac >- (rpt gen_tac >> strip_tac >> drule_all peak_emit_step_fresh_label >>
               disch_then (qspec_then `allowed` strip_assume_tac) >>
               fs[IN_DIFF] >> irule peak_region_step_no_code >>
               qpat_x_assum `fresh_label _ _ = _` mp_tac >>
               simp[fresh_label_def] >> strip_tac >> gvs[all_blocks_def]) >>
  metis_tac[peak_region_step_new_block]
QED

Theorem peak_region_step_bind[local]:
  peak_open_region_step window allowed binds st (SND (m st)) /\
  (!x s. compile_state_ok s ==> peak_open_region_step window allowed binds s (SND (f x s))) ==>
  peak_open_region_step window allowed binds st (SND (comp_bind m f st))
Proof
  Cases_on `m st` >> simp[comp_bind_def] >> strip_tac >>
  irule peak_region_step_compose >> goal_assum drule >>
  first_x_assum irule >> fs[peak_open_region_step_def, peak_emit_step_def]
QED

Theorem peak_copy_step_to_region_step:
  peak_copy_step a b ==> peak_open_region_step window {} {} a b
Proof
  simp[peak_copy_step_def] >> strip_tac >> irule peak_region_step_no_critical >>
  fs[peak_emit_step_def, EVERY_MEM] >> metis_tac[]
QED

(* A loop template can use its three reserved destinations before binding
   them.  The floor is shared by the template so that ASSIGN to the loop
   counter remains legal after the recursive copy. *)
Definition peak_copy_open_def[local]:
  peak_copy_open floor allowed a b <=>
    peak_emit_step allowed a b /\ a.cs_next_var <= b.cs_next_var /\
    EVERY (\i.
      ~MEM i.inst_opcode
        [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
         INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI] /\
      EVERY (\v. ?n. floor <= n /\ v = STRING #"%" (toString n))
        i.inst_outputs /\
      EVERY (\lbl. lbl IN allowed UNION set (added_labels a b))
        (get_successors i)) (added_insts a b)
End

Definition peak_copy_suffix_def[local]:
  peak_copy_suffix a b =
    if b.cs_current_bb = a.cs_current_bb then
      DROP (LENGTH a.cs_current_insts) b.cs_current_insts
    else b.cs_current_insts
End

Theorem peak_copy_closed[local]:
  peak_copy_step a b <=>
    peak_copy_open a.cs_next_var {} a b /\
    EVERY (\i. ~MEM i.inst_opcode [JMP; JNZ; DJMP]) (peak_copy_suffix a b)
Proof
  simp[peak_copy_step_def, peak_copy_open_def, peak_copy_suffix_def, CONJ_ASSOC]
QED

Theorem peak_copy_open_compose[local]:
  peak_copy_open floor allowed a b /\ peak_copy_open floor allowed b c ==>
  peak_copy_open floor allowed a c
Proof
  simp[peak_copy_open_def] >> strip_tac >>
  conj_tac >- metis_tac[peak_emit_step_compose] >>
  `a.cs_next_var <= c.cs_next_var` by decide_tac >> simp[] >>
  `cs_extends a b /\ cs_extends b c` by fs[peak_emit_step_def] >>
  drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
  drule_all compilerInstructionSuffixTheory.added_insts_append >> disch_then SUBST1_TAC >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_copy_open_weaken[local]:
  floor <= n /\ allowed SUBSET more /\ peak_copy_open n allowed a b ==>
  peak_copy_open floor more a b
Proof
  simp[peak_copy_open_def] >> strip_tac >>
  conj_tac >- metis_tac[peak_emit_step_mono] >>
  fs[EVERY_MEM, SUBSET_DEF] >> metis_tac[LESS_EQ_TRANS]
QED

Theorem peak_same_current_prefix[local]:
  cs_extends a b /\ compile_state_ok b /\
  b.cs_current_bb = a.cs_current_bb ==>
  isPREFIX a.cs_current_insts b.cs_current_insts
Proof
  strip_tac >> drule peak_extend_current >> strip_tac >>
  `bb = <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>` by
    (irule peak_blocks_same_label >> conj_tac >- simp[] >>
     qexists_tac `b` >> fs[all_blocks_def]) >>
  gvs[IS_PREFIX_APPEND]
QED

Theorem peak_same_current_chain[local]:
  cs_extends a b /\ cs_extends b c /\ compile_state_ok c /\
  c.cs_current_bb = a.cs_current_bb ==> b.cs_current_bb = a.cs_current_bb
Proof
  strip_tac >>
  CCONTR_TAC >>
  fs[cs_extends_def] >>
  rename1 `b.cs_blocks = new ++ _` >>
  `new <> []` by (strip_tac >> gvs[]) >>
  `MEM (LAST new) b.cs_blocks` by simp[MEM_LAST_NOT_NIL] >>
  `MEM (LAST new) c.cs_blocks` by simp[MEM_LAST_NOT_NIL] >>
  gvs[compile_state_ok_def, MEM_MAP] >> metis_tac[]
QED

Theorem peak_copy_suffix_compose[local]:
  cs_extends a b /\ cs_extends b c /\ compile_state_ok b /\ compile_state_ok c ==>
  (c.cs_current_bb = b.cs_current_bb ==>
    peak_copy_suffix a c = peak_copy_suffix a b ++ peak_copy_suffix b c) /\
  (c.cs_current_bb <> b.cs_current_bb ==>
    peak_copy_suffix a c = peak_copy_suffix b c)
Proof
  strip_tac >> conj_tac
  >- (strip_tac >>
      `isPREFIX b.cs_current_insts c.cs_current_insts` by
        metis_tac[peak_same_current_prefix] >>
      Cases_on `b.cs_current_bb = a.cs_current_bb`
      >- (`isPREFIX a.cs_current_insts b.cs_current_insts` by
            metis_tac[peak_same_current_prefix] >>
          gvs[IS_PREFIX_APPEND] >>
          simp[peak_copy_suffix_def, DROP_APPEND, DROP_LENGTH_TOO_LONG,
               DECIDE ``n + m - n = m /\ n <= n + m /\ n <= m + n /\
                         n - (m + n) = 0``]) >>
      gvs[IS_PREFIX_APPEND, peak_copy_suffix_def, DROP_LENGTH_APPEND]) >>
  strip_tac >>
  `c.cs_current_bb <> a.cs_current_bb` by metis_tac[peak_same_current_chain] >>
  simp[peak_copy_suffix_def]
QED

Theorem peak_copy_step_compose[local]:
  peak_copy_step a b /\ peak_copy_step b c ==> peak_copy_step a c
Proof
  simp[peak_copy_closed] >> strip_tac >> conj_tac
  >- (irule peak_copy_open_compose >> qexists_tac `b` >> simp[] >>
      irule peak_copy_open_weaken >> qexistsl_tac [`{}`, `b.cs_next_var`] >>
      fs[peak_copy_open_def]) >>
  `cs_extends a b /\ cs_extends b c /\ compile_state_ok b /\ compile_state_ok c` by
    fs[peak_copy_open_def, peak_emit_step_def] >>
  drule_all peak_copy_suffix_compose >>
  Cases_on `c.cs_current_bb = b.cs_current_bb` >> simp[] >>
  disch_then SUBST1_TAC >> simp[EVERY_APPEND]
QED

Theorem peak_copy_same_block_inst[local]:
  b.cs_current_bb = a.cs_current_bb /\ b.cs_blocks = a.cs_blocks /\
  b.cs_current_insts = a.cs_current_insts ++ [i] ==>
  added_insts a b = [i] /\ added_labels a b = [] /\ peak_copy_suffix a b = [i]
Proof
  strip_tac >> `state_insts b = state_insts a ++ [i]` by
    simp[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  simp[added_insts_def, added_labels_def, peak_copy_suffix_def, all_blocks_def,
       MAP_APPEND, DROP_LENGTH_APPEND]
QED

Theorem peak_copy_emit_op_data[local]:
  SND (emit_op opc ops a) = b ==>
  b.cs_next_var = a.cs_next_var + 1 /\
  bound_labels b = bound_labels a /\ b.cs_next_label = a.cs_next_label /\
  added_insts a b = [mk_inst a.cs_next_id opc ops [STRING #"%" (toString a.cs_next_var)]] /\
  added_labels a b = [] /\
  peak_copy_suffix a b = [mk_inst a.cs_next_id opc ops [STRING #"%" (toString a.cs_next_var)]]
Proof
  strip_tac >>
  `b.cs_current_bb = a.cs_current_bb /\ b.cs_blocks = a.cs_blocks /\
   b.cs_current_insts = a.cs_current_insts ++
     [mk_inst a.cs_next_id opc ops [STRING #"%" (toString a.cs_next_var)]] /\
   b.cs_next_var = a.cs_next_var + 1 /\
   bound_labels b = bound_labels a /\ b.cs_next_label = a.cs_next_label` by
    gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
        fresh_id_def, fresh_var_def, emit_def, bound_labels_def] >>
  drule_all peak_copy_same_block_inst >> simp[]
QED

Theorem peak_copy_emit_inst_data[local]:
  SND (emit_inst opc ops outs a) = b ==>
  b.cs_next_var = a.cs_next_var /\
  bound_labels b = bound_labels a /\ b.cs_next_label = a.cs_next_label /\
  added_insts a b = [mk_inst a.cs_next_id opc ops outs] /\
  added_labels a b = [] /\
  peak_copy_suffix a b = [mk_inst a.cs_next_id opc ops outs]
Proof
  strip_tac >>
  `b.cs_current_bb = a.cs_current_bb /\ b.cs_blocks = a.cs_blocks /\
   b.cs_current_insts = a.cs_current_insts ++ [mk_inst a.cs_next_id opc ops outs] /\
   b.cs_next_var = a.cs_next_var /\
   bound_labels b = bound_labels a /\ b.cs_next_label = a.cs_next_label` by
    gvs[emit_inst_def, comp_bind_def, comp_ignore_bind_def,
        fresh_id_def, emit_def, bound_labels_def] >>
  drule_all peak_copy_same_block_inst >> simp[]
QED

Theorem peak_copy_emit_void_alt[local]:
  emit_void opc ops = emit_inst opc ops []
Proof
  simp[emit_void_def, emit_inst_def]
QED

Theorem peak_copy_emit_ordinary[local]:
  compile_state_ok a /\
  MEM opc [ADD; MLOAD; AND; MCOPY; NOT; MSTORE; LT; ISZERO; MUL; GT; ASSERT] ==>
  peak_copy_step a (SND (emit_op opc ops a)) /\
  peak_copy_step a (SND (emit_void opc ops a))
Proof
  strip_tac >>
  `get_successors (mk_inst 0 opc ops []) = []` by
    gvs[get_successors_def, mk_inst_def, is_terminator_def] >>
  `!id outs. get_successors (mk_inst id opc ops outs) = []` by
    (pure_rewrite_tac[get_successors_def, mk_inst_def] >>
     qpat_x_assum `get_successors _ = []` mp_tac >>
     pure_rewrite_tac[get_successors_def, mk_inst_def] >> simp[]) >>
  `peak_emit_step {} a (SND (emit_op opc ops a)) /\
   peak_emit_step {} a (SND (emit_inst opc ops [] a))` by
    simp[peak_emit_step_emit_helpers] >>
  rewrite_tac[peak_copy_emit_void_alt] >>
  qabbrev_tac `b = SND (emit_op opc ops a)` >>
  qabbrev_tac `c = SND (emit_inst opc ops [] a)` >>
  `SND (emit_op opc ops a) = b` by simp[Abbr `b`] >>
  `SND (emit_inst opc ops [] a) = c` by simp[Abbr `c`] >>
  drule peak_copy_emit_op_data >> strip_tac >>
  drule peak_copy_emit_inst_data >> strip_tac >>
  simp[peak_copy_closed, peak_copy_open_def] >>
  fs[mk_inst_def] >> metis_tac[LESS_EQ_REFL]
QED

Overload peak_copy_assignment_at =
  ``\a labels input bb k.
    extend_copy_assigned_at
      (if bb.bb_label = a.cs_current_bb then input else labels bb.bb_label)
      (if bb.bb_label = a.cs_current_bb then LENGTH a.cs_current_insts else 0)
      bb.bb_instructions k``

(* The entry variables of a reserved label are fixed across substeps
   until the loop using those labels has been assembled. *)
Definition peak_copy_assignment_def[local]:
  peak_copy_assignment allowed pending input output a b <=>
    cs_extends a b /\ compile_state_ok b /\
    ?labels.
      (!lbl. lbl IN allowed \/ ~MEM lbl (added_labels a b) ==>
             labels lbl = pending lbl) /\
      (!bb k. peak_new_position a b bb k ==>
        let inst = EL k bb.bb_instructions in
          (!v. MEM (Var v) inst.inst_operands ==>
               peak_copy_assignment_at a labels input bb k v) /\
          (!lbl. MEM lbl (extend_window_targets inst) ==>
            (lbl IN allowed \/ MEM lbl (added_labels a b)) /\
            !v. labels lbl v ==>
              peak_copy_assignment_at a labels input bb (SUC k) v)) /\
      (!v. output v ==>
        peak_copy_assignment_at a labels input
          <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>
          (LENGTH b.cs_current_insts) v)
End

Theorem peak_bound_labels_append[local]:
  cs_extends a b ==>
  bound_labels b = bound_labels a UNION set (added_labels a b)
Proof
  strip_tac >> drule block_labels_cs_extends >>
  disch_then (mp_tac o AP_TERM ``set : string list -> string set``) >>
  simp[bound_labels_def, all_blocks_def, MAP_APPEND, MAP_REVERSE,
       LIST_TO_SET_APPEND, UNION_COMM, EXTENSION] >> metis_tac[]
QED

Triviality peak_copy_assignment_new_label:
  cs_extends b c /\ compile_state_ok c /\ MEM lbl (added_labels b c) ==>
  lbl NOTIN bound_labels b
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks c))` by
    fs[compile_state_ok_def, all_blocks_def, MAP_APPEND, MAP_REVERSE,
       ALL_DISTINCT_APPEND, MEM_REVERSE] >>
  drule block_labels_cs_extends >>
  disch_then SUBST_ALL_TAC >>
  fs[ALL_DISTINCT_APPEND, bound_labels_def, EVERY_MEM, all_blocks_def,
     MAP_APPEND, MAP_REVERSE, MEM_REVERSE] >>
  metis_tac[]
QED

Triviality peak_copy_assignment_same_label:
  k <= LENGTH bb.bb_instructions /\ bb'.bb_label = bb.bb_label /\
  bb'.bb_instructions = bb.bb_instructions ++ suffix /\
  labels' bb.bb_label = labels bb.bb_label ==>
  (peak_copy_assignment_at a labels' input bb' k v <=>
   peak_copy_assignment_at a labels input bb k v)
Proof
  strip_tac >> simp[extend_copy_assigned_at_append]
QED

Triviality peak_copy_assignment_later:
  cs_extends a b /\ compile_state_ok b /\ cs_extends b c /\ compile_state_ok c /\
  (bb.bb_label = b.cs_current_bb \/
   MEM bb.bb_label (added_labels b c)) /\
  (bb.bb_label = b.cs_current_bb ==>
     LENGTH b.cs_current_insts <= k /\
     isPREFIX b.cs_current_insts bb.bb_instructions) /\
  (!lbl. lbl IN bound_labels b ==> labels lbl = first lbl) /\
  (!lbl. MEM lbl (added_labels b c) ==> labels lbl = second lbl) /\
  (!v. middle v ==> peak_copy_assignment_at a first input
    <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>
    (LENGTH b.cs_current_insts) v) /\
  peak_copy_assignment_at b second middle bb k v ==>
  peak_copy_assignment_at a labels input bb k v
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) >> disch_tac >>
  Cases_on `bb.bb_label = b.cs_current_bb`
  >- (`b.cs_current_bb IN bound_labels b` by simp[bound_labels_def] >>
      `labels bb.bb_label = first bb.bb_label` by metis_tac[] >>
      `(if bb.bb_label = a.cs_current_bb then LENGTH a.cs_current_insts else 0) <=
       LENGTH b.cs_current_insts` by
        (IF_CASES_TAC >> simp[] >>
         `b.cs_current_bb = a.cs_current_bb` by metis_tac[] >>
         drule_all peak_same_current_prefix >> simp[IS_PREFIX_APPEND] >>
         strip_tac >> simp[]) >>
      fs[IS_PREFIX_APPEND] >>
      irule extend_copy_assigned_at_compose >>
      qexistsl_tac [`LENGTH b.cs_current_insts`,`middle`] >>
      gvs[extend_copy_assigned_at_append]) >>
  `a.cs_current_bb IN bound_labels b` by
    (qpat_assum `cs_extends a b` (mp_tac o MATCH_MP peak_bound_labels_append) >>
     simp[bound_labels_def]) >>
  `bb.bb_label <> a.cs_current_bb` by metis_tac[peak_copy_assignment_new_label] >>
  fs[]
QED

Definition peak_copy_action_def[local]:
  peak_copy_action m <=>
    !a. compile_state_ok a ==> peak_copy_step a (SND (m a))
End

Triviality peak_copy_assignment_transfer:
  cs_extends a b /\ compile_state_ok b /\ cs_extends b c /\ compile_state_ok c /\
  MEM bb (all_blocks c) /\ ~MEM bb b.cs_blocks /\
  (bb.bb_label = b.cs_current_bb ==> LENGTH b.cs_current_insts <= k) /\
  (!lbl. lbl IN bound_labels b ==> labels lbl = first lbl) /\
  (!lbl. MEM lbl (added_labels b c) ==> labels lbl = second lbl) /\
  (!v. middle v ==> peak_copy_assignment_at a first input
    <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>
    (LENGTH b.cs_current_insts) v) /\
  peak_copy_assignment_at b second middle bb k v ==>
  peak_copy_assignment_at a labels input bb k v
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`b` |-> `b`, `c` |-> `c`, `first` |-> `first`,
    `second` |-> `second`, `middle` |-> `middle`] peak_copy_assignment_later) >>
  `bb.bb_label = b.cs_current_bb \/ MEM bb.bb_label (added_labels b c)` by
    metis_tac[peak_position_old_block] >>
  asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `cs_extends b c` (strip_assume_tac o MATCH_MP peak_extend_current) >>
  `bb = bb'` by metis_tac[peak_blocks_same_label] >>
  simp[IS_PREFIX_APPEND] >> metis_tac[]
QED

Triviality peak_copy_assignment_compose:
  peak_copy_assignment allowed pending input middle a b /\
  peak_copy_assignment allowed pending middle output b c ==>
  peak_copy_assignment allowed pending input output a c
Proof
  simp[peak_copy_assignment_def, LET_THM] >> strip_tac >>
  rename1 `!lbl. (lbl IN allowed \/ ~MEM lbl (added_labels a b)) ==>
                  first lbl = pending lbl` >>
  rename1 `!lbl. (lbl IN allowed \/ ~MEM lbl (added_labels b c)) ==>
                  second lbl = pending lbl` >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `added_labels a c = added_labels a b ++ added_labels b c` by
    metis_tac[peak_added_labels_append] >>
  qabbrev_tac `labels = \lbl. if MEM lbl (added_labels b c) then second lbl else first lbl` >>
  `!lbl. lbl IN allowed ==> labels lbl = pending lbl` by simp[Abbr `labels`] >>
  `!lbl. lbl IN bound_labels b ==> labels lbl = first lbl` by
    (rpt strip_tac >> `~MEM lbl (added_labels b c)` by
       metis_tac[peak_copy_assignment_new_label] >>
     simp[Abbr `labels`]) >>
  `!lbl. MEM lbl (added_labels a b) ==> labels lbl = first lbl` by
    (qpat_assum `cs_extends a b` (mp_tac o MATCH_MP peak_bound_labels_append) >>
     strip_tac >> gen_tac >> strip_tac >>
     `lbl IN bound_labels b` by simp[] >> metis_tac[]) >>
  `!lbl. MEM lbl (added_labels b c) ==> labels lbl = second lbl` by
    simp[Abbr `labels`] >>
  simp[] >> qexists_tac `labels` >>
  conj_tac >- (simp[Abbr `labels`] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `peak_new_position b c bb k`
      >- (`!j v. k <= j /\ peak_copy_assignment_at b second middle bb j v ==>
                 peak_copy_assignment_at a labels input bb j v` by
            (rpt strip_tac >>
             match_mp_tac (Q.INST [`b` |-> `b`, `c` |-> `c`, `first` |-> `first`,
               `second` |-> `second`, `middle` |-> `middle`] peak_copy_assignment_transfer) >>
             fs[peak_new_position_def, all_blocks_def] >>
             strip_tac >>
             qpat_x_assum `_ = _ ==> LENGTH b.cs_current_insts <= _` mp_tac >>
             fs[] >> strip_tac >>
             irule LESS_EQ_TRANS >> qexists_tac `k` >> fs[]) >>
          metis_tac[LESS_EQ_REFL, LESS_EQ_SUC_REFL]) >>
      drule_all peak_new_position_split >> strip_tac >>
      `old.bb_label IN bound_labels b` by
        (fs[peak_new_position_def, bound_labels_def, all_blocks_def, MEM_MAP] >>
         metis_tac[]) >>
      `!j v. j <= LENGTH old.bb_instructions /\
              peak_copy_assignment_at a first input old j v ==>
              peak_copy_assignment_at a labels input bb j v` by
        metis_tac[peak_copy_assignment_same_label] >>
      `SUC k <= LENGTH old.bb_instructions` by fs[peak_new_position_def] >>
      metis_tac[LESS_EQ_TRANS, LESS_EQ_SUC_REFL]) >>
  gen_tac >> disch_tac >>
  `peak_copy_assignment_at a labels input
    <|bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts|>
    (LENGTH c.cs_current_insts) v` suffices_by simp[] >>
  match_mp_tac (Q.INST [`b` |-> `b`, `c` |-> `c`, `first` |-> `first`,
    `second` |-> `second`, `middle` |-> `middle`] peak_copy_assignment_transfer) >>
  simp[all_blocks_def] >> conj_tac
  >- (strip_tac >>
      `MEM <|bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts|>
           c.cs_blocks` by metis_tac[peak_finished_blocks_extend] >>
      qpat_assum `compile_state_ok c`
        (mp_tac o CONJUNCT2 o REWRITE_RULE [compile_state_ok_def]) >>
      simp[MEM_MAP] >> disj1_tac >> qexists_tac
        `<|bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts|>` >>
      simp[]) >>
  strip_tac >>
  drule_all peak_same_current_prefix >> simp[IS_PREFIX_APPEND] >>
  strip_tac >> simp[]
QED

Triviality peak_copy_assignment_weaken_output:
  peak_copy_assignment allowed pending input output a b /\
  (!v. weaker v ==> output v) ==>
  peak_copy_assignment allowed pending input weaker a b
Proof
  simp[peak_copy_assignment_def] >> metis_tac[]
QED

Triviality peak_copy_assignment_append_inst:
  cs_extends a b /\ compile_state_ok b /\
  b.cs_blocks = a.cs_blocks /\ b.cs_current_bb = a.cs_current_bb /\
  b.cs_current_insts = a.cs_current_insts ++ [inst] /\
  (!v. MEM (Var v) inst.inst_operands ==> input v) /\
  (!lbl. MEM lbl (extend_window_targets inst) ==>
    lbl IN allowed /\ !v. pending lbl v ==> input v \/ MEM v inst.inst_outputs) ==>
  peak_copy_assignment allowed pending input
    (\v. input v \/ MEM v inst.inst_outputs) a b
Proof
  strip_tac >>
  drule_all peak_copy_same_block_inst >> strip_tac >>
  simp[peak_copy_assignment_def] >> qexists_tac `pending` >> simp[] >>
  conj_tac
  >- (simp[peak_new_position_def, all_blocks_def] >>
      rpt gen_tac >> strip_tac >> gvs[] >>
      `k = LENGTH a.cs_current_insts` by decide_tac >>
      asm_simp_tac (srw_ss()) [extend_copy_assigned_at_suc, EL_APPEND_EQN] >>
      metis_tac[]) >>
  simp[GSYM ADD1, extend_copy_assigned_at_suc, EL_APPEND_EQN]
QED

Definition peak_copy_assignment_action_def[local]:
  peak_copy_assignment_action allowed pending opened input output m <=>
    !a. compile_state_ok a /\
        DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
        EVERY (label_external a) opened ==>
      let b = SND (m a) in
        peak_copy_assignment allowed pending input (output (FST (m a))) a b /\
        a.cs_next_label <= b.cs_next_label /\
        EVERY (\lbl. MEM lbl (added_labels a b)) opened /\
        (!lbl. label_external a lbl /\ ~MEM lbl opened ==> label_external b lbl)
End

Triviality peak_copy_assignment_action_bind:
  peak_copy_assignment_action allowed pending left input middle m /\
  (!x. peak_copy_assignment_action allowed pending right (middle x) output (next x)) /\
  DISJOINT (set left) (set right) ==>
  peak_copy_assignment_action allowed pending (left ++ right) input output
    (comp_bind m next)
Proof
  simp[peak_copy_assignment_action_def, EVERY_APPEND, LET_THM] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `m a` >> gvs[comp_bind_def] >>
  rename1 `m a = (x,b)` >>
  qpat_x_assum `!s. _ ==> peak_copy_assignment _ _ _ _ s _ /\ _`
    (qspec_then `a` mp_tac) >> simp[] >> strip_tac >>
  `compile_state_ok b /\ cs_extends a b` by fs[peak_copy_assignment_def] >>
  `DISJOINT allowed (compiler_labels_future b.cs_next_label)` by
    (imp_res_tac compiler_labels_future_antimono >>
     fs[SUBSET_DEF, IN_DISJOINT] >> metis_tac[]) >>
  `EVERY (label_external b) right` by
    (fs[EVERY_MEM, IN_DISJOINT] >> metis_tac[]) >>
  qpat_x_assum `!x a. _ ==> peak_copy_assignment _ _ _ _ a _ /\ _`
    (qspecl_then [`x`,`b`] mp_tac) >> simp[] >> strip_tac >>
  `cs_extends b (SND (next x b))` by fs[peak_copy_assignment_def] >>
  `added_labels a (SND (next x b)) =
   added_labels a b ++ added_labels b (SND (next x b))` by
    metis_tac[peak_added_labels_append] >>
  `a.cs_next_label <= (SND (next x b)).cs_next_label` by
    metis_tac[LESS_EQ_TRANS] >>
  asm_rewrite_tac[] >>
  conj_tac >- metis_tac[peak_copy_assignment_compose] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Triviality peak_copy_assignment_action_ignore:
  peak_copy_assignment_action allowed pending left input (\_. middle) m /\
  peak_copy_assignment_action allowed pending right middle output next /\
  DISJOINT (set left) (set right) ==>
  peak_copy_assignment_action allowed pending (left ++ right) input output
    (comp_ignore_bind m next)
Proof
  rewrite_tac[comp_ignore_bind_def] >>
  strip_tac >> irule peak_copy_assignment_action_bind >> simp[] >>
  qexists_tac `\_. middle` >> simp[]
QED

Triviality peak_copy_assignment_action_weaken:
  peak_copy_assignment_action allowed pending opened input larger m /\
  (!x v. output x v ==> larger x v) ==>
  peak_copy_assignment_action allowed pending opened input output m
Proof
  simp[peak_copy_assignment_action_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `a` mp_tac) >> simp[] >> strip_tac >>
  irule peak_copy_assignment_weaken_output >>
  goal_assum (drule_at Any) >> metis_tac[]
QED

Triviality peak_copy_assignment_same_code:
  compile_state_ok b /\
  b.cs_current_bb = a.cs_current_bb /\ b.cs_blocks = a.cs_blocks /\
  b.cs_current_insts = a.cs_current_insts ==>
  peak_copy_assignment allowed pending input input a b
Proof
  strip_tac >>
  `all_blocks a = all_blocks b` by simp[all_blocks_def] >>
  `added_labels a b = []` by simp[added_labels_def] >>
  `cs_extends a b` by metis_tac[cs_extends_same_block, IS_PREFIX_REFL] >>
  simp[peak_copy_assignment_def] >>
  qexists_tac `pending` >>
  simp[peak_new_position_def, extend_copy_assigned_at_def, all_blocks_def] >>
  rpt strip_tac >> gvs[] >> decide_tac
QED

Triviality peak_copy_assignment_action_return[simp]:
  peak_copy_assignment_action allowed pending [] input (\_. input) (comp_return x)
Proof
  simp[peak_copy_assignment_action_def, comp_return_def, ETA_AX,
       peak_copy_assignment_same_code]
QED

Triviality peak_copy_assignment_action_inst:
  (!v. MEM (Var v) ops ==> input v) /\
  (!id lbl. MEM lbl (extend_window_targets (mk_inst id opc ops outs)) ==>
    lbl IN allowed /\ !v. pending lbl v ==> input v \/ MEM v outs) ==>
  peak_copy_assignment_action allowed pending [] input (\x v. input v \/ MEM v outs)
    (emit_inst opc ops outs)
Proof
  simp[peak_copy_assignment_action_def, LET_THM] >> rpt strip_tac
  >- (irule (SIMP_RULE (srw_ss()) [mk_inst_def]
         (Q.INST [`inst` |-> `mk_inst a.cs_next_id opc ops outs`]
           peak_copy_assignment_append_inst)) >>
      fs[emit_inst_def, comp_bind_def, fresh_id_def, emit_def, mk_inst_def,
         cs_extends_same_block, IS_PREFIX_APPEND, compile_state_ok_def,
         bound_labels_def] >>
      metis_tac[]) >>
  fs[emit_inst_def, comp_bind_def, fresh_id_def, emit_def, mk_inst_def,
     label_external_def, bound_labels_def]
QED

Triviality peak_copy_assignment_action_op:
  (!v. MEM (Var v) ops ==> input v) /\
  opc <> JMP /\ opc <> JNZ /\ opc <> DJMP ==>
  peak_copy_assignment_action allowed pending [] input (\x v. input v \/ x = Var v)
    (emit_op opc ops)
Proof
  simp[peak_copy_assignment_action_def, emit_op_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
  rpt strip_tac >> fs[label_external_def, bound_labels_def] >>
  qabbrev_tac `out = STRING #"%" (toString a.cs_next_var)` >>
  qmatch_goalsub_abbrev_tac `peak_copy_assignment _ _ _ _ a b` >>
  `peak_copy_assignment allowed pending input
     (\v. input v \/ MEM v (mk_inst a.cs_next_id opc ops [out]).inst_outputs)
     a b` suffices_by simp[mk_inst_def, EQ_SYM_EQ] >>
  match_mp_tac (Q.INST [`inst` |-> `mk_inst a.cs_next_id opc ops [out]`]
    peak_copy_assignment_append_inst) >>
  fs[Abbr `b`, mk_inst_def, cs_extends_same_block, IS_PREFIX_APPEND,
     compile_state_ok_def, bound_labels_def] >>
  Cases_on `opc` >> fs[loweringCallBudgetHistoryTheory.extend_window_targets_def]
QED

Triviality peak_copy_assignment_new_block:
  compile_state_ok a /\ label_external a lbl /\
  new_block lbl a = (old,b) ==>
  peak_copy_assignment allowed pending input (pending lbl) a b
Proof
  strip_tac >> drule_all compile_state_ok_new_block >> strip_tac >>
  `lbl <> a.cs_current_bb` by fs[label_external_def, bound_labels_def] >>
  drule cs_extends_new_block >> strip_tac >>
  simp[peak_copy_assignment_def] >> qexists_tac `pending` >>
  gvs[new_block_def, all_blocks_def, peak_new_position_def,
      extend_copy_assigned_at_def] >>
  rpt gen_tac >> strip_tac >> gvs[]
QED

Triviality peak_copy_assignment_open_block:
  peak_copy_assignment_action allowed pending [lbl] input
    (\_. pending lbl) (new_block lbl)
Proof
  simp[peak_copy_assignment_action_def, LET_THM] >> rpt strip_tac
  >- (Cases_on `new_block lbl a` >>
      metis_tac[peak_copy_assignment_new_block, pairTheory.SND])
  >- simp[new_block_def]
  >- (`all_blocks (SND (new_block lbl a)) =
       all_blocks a ++ [<|bb_label := lbl; bb_instructions := []|>]` by
        metis_tac[peak_new_block_stream] >>
      `added_labels a (SND (new_block lbl a)) = [lbl]` by
        (irule peak_added_labels_from_stream >> simp[MAP_APPEND]) >>
      simp[]) >>
  fs[label_external_def, bound_labels_def, new_block_def] >> metis_tac[]
QED

Triviality peak_copy_assignment_close_labels:
  peak_copy_assignment (allowed UNION closed)
    (\l. if l IN closed then inner l else pending l) input output a b /\
  closed SUBSET set (added_labels a b) /\ DISJOINT allowed closed ==>
  peak_copy_assignment allowed pending input output a b
Proof
  simp[peak_copy_assignment_def, SUBSET_DEF, IN_DISJOINT, IN_UNION] >>
  strip_tac >> qexists_tac `labels` >> simp[] >>
  conj_tac
  >- (gen_tac >> strip_tac >>
      `lbl NOTIN closed` by metis_tac[] >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >> res_tac >> metis_tac[]
QED

Triviality peak_copy_assignment_keep_bind:
  peak_copy_assignment_action allowed pending [] input middle m /\
  (!x. peak_copy_assignment_action allowed pending opened (middle x) output (next x)) ==>
  peak_copy_assignment_action allowed pending opened input output (comp_bind m next)
Proof
  metis_tac[peak_copy_assignment_action_bind, APPEND, LIST_TO_SET, DISJOINT_EMPTY]
QED

Triviality peak_copy_assignment_inst_ignore:
  (!v. MEM (Var v) ops ==> input v) /\
  (!id lbl. MEM lbl (extend_window_targets (mk_inst id opc ops outs)) ==>
    lbl IN allowed /\ !v. pending lbl v ==> input v \/ MEM v outs) /\
  peak_copy_assignment_action allowed pending opened
    (\v. input v \/ MEM v outs) output next ==>
  peak_copy_assignment_action allowed pending opened input output
    (comp_ignore_bind (emit_inst opc ops outs) next)
Proof
  strip_tac >>
  irule (SIMP_RULE (srw_ss()) [APPEND]
    (Q.INST [`left` |-> `[] : string list`] peak_copy_assignment_action_ignore)) >>
  qexists_tac `\v. input v \/ MEM v outs` >>
  simp[] >> irule peak_copy_assignment_action_inst >> metis_tac[]
QED

Triviality peak_copy_assignment_op_bind:
  (!v. MEM (Var v) ops ==> input v) /\
  opc <> JMP /\ opc <> JNZ /\ opc <> DJMP /\
  (!x. peak_copy_assignment_action allowed pending opened
    (\v. input v \/ x = Var v) output (next x)) ==>
  peak_copy_assignment_action allowed pending opened input output
    (comp_bind (emit_op opc ops) next)
Proof
  strip_tac >> irule peak_copy_assignment_keep_bind >>
  qexists_tac `\x v. input v \/ x = Var v` >>
  simp[] >> irule peak_copy_assignment_action_op >> metis_tac[]
QED

Triviality peak_copy_assignment_open_ignore:
  ~MEM lbl opened /\
  peak_copy_assignment_action allowed pending opened (pending lbl) output next ==>
  peak_copy_assignment_action allowed pending (lbl::opened) input output
    (comp_ignore_bind (new_block lbl) next)
Proof
  strip_tac >>
  irule (SIMP_RULE (srw_ss()) [APPEND, IN_DISJOINT]
    (Q.INST [`left` |-> `[lbl]`] peak_copy_assignment_action_ignore)) >>
  simp[] >> qexists_tac `pending lbl` >> simp[peak_copy_assignment_open_block]
QED

Triviality peak_copy_assignment_emit_void:
  (!v. MEM (Var v) ops ==> input v) /\
  opc <> JMP /\ opc <> JNZ /\ opc <> DJMP ==>
  peak_copy_assignment_action allowed pending [] input (\_. input) (emit_void opc ops)
Proof
  simp[peak_copy_emit_void_alt] >> strip_tac >>
  irule (SIMP_RULE (srw_ss()) [ETA_AX]
    (Q.INST [`outs` |-> `[] : string list`] peak_copy_assignment_action_inst)) >>
  simp[] >>
  Cases_on `opc` >> fs[loweringCallBudgetHistoryTheory.extend_window_targets_def]
QED

Triviality peak_copy_assignment_reserve_loop:
  (!co bo ex ctr.
    co <> bo /\ co <> ex /\ bo <> ex ==>
    peak_copy_assignment_action (allowed UNION {co; bo; ex})
      (\l v. if l IN {co; bo; ex} then input v \/ v = ctr else pending l v)
      [co; bo; ex] input (\_. input) (f co bo ex ctr)) ==>
  peak_copy_assignment_action allowed pending [] input (\_. input)
    (do co <- fresh_label cs; bo <- fresh_label bs; ex <- fresh_label es;
        ctr <- fresh_var; f co bo ex ctr
     od)
Proof
  strip_tac >>
  simp[peak_copy_assignment_action_def, comp_bind_def, fresh_label_def,
       fresh_var_def, LET_THM] >>
  rpt gen_tac >> strip_tac >>
  qmatch_goalsub_abbrev_tac `SND (f co bo ex ctr p)` >>
  `p.cs_next_label = a.cs_next_label + 3 /\ bound_labels p = bound_labels a` by
    simp[Abbr `p`, bound_labels_def] >>
  `compile_state_ok p` by
    (fs[Abbr `p`, compile_state_ok_def, bound_labels_def, IN_DISJOINT,
        compiler_labels_future_def] >>
     metis_tac[DECIDE ``n + 3 <= k ==> n <= k``]) >>
  `{co; bo; ex} SUBSET compiler_labels_future a.cs_next_label` by
    simp[Abbr `co`, Abbr `bo`, Abbr `ex`, fresh_label_output_in_future] >>
  `DISJOINT allowed {co; bo; ex}` by
    (fs[IN_DISJOINT, SUBSET_DEF] >> metis_tac[]) >>
  `DISJOINT (allowed UNION {co; bo; ex}) (compiler_labels_future p.cs_next_label)` by
    (fs[IN_DISJOINT, compiler_labels_future_def, Abbr `co`, Abbr `bo`, Abbr `ex`,
        fresh_label_output_in_future] >>
     metis_tac[DECIDE ``n + 3 <= k ==> n <= k``]) >>
  `!nm k. a.cs_next_label <= k ==> fresh_label_output nm k NOTIN bound_labels a` by
    (fs[compile_state_ok_def, IN_DISJOINT] >>
     metis_tac[fresh_label_output_in_future]) >>
  `label_external p co /\ label_external p bo /\ label_external p ex` by
    fs[label_external_def, Abbr `co`, Abbr `bo`, Abbr `ex`,
       fresh_label_output_in_future,
       DECIDE ``n <= n + 1 /\ n <= n + 2 /\ ~(n + 3 <= n) /\
                 ~(n + 3 <= n + 1) /\ ~(n + 3 <= n + 2)``] >>
  `co <> bo /\ co <> ex /\ bo <> ex` by
    (simp[Abbr `co`, Abbr `bo`, Abbr `ex`] >>
     rpt strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  qpat_x_assum `!co bo ex ctr. _ ==> _`
    (qspecl_then [`co`,`bo`,`ex`,`ctr`] mp_tac) >>
  simp[peak_copy_assignment_action_def, LET_THM] >>
  disch_then (qspec_then `p` mp_tac) >>
  impl_tac >-
    (fs[label_external_def, IN_DISJOINT] >> metis_tac[]) >>
  simp[] >> strip_tac >>
  qabbrev_tac `b = SND (f co bo ex ctr p)` >>
  `peak_copy_assignment allowed pending input input p b` by
    (irule peak_copy_assignment_close_labels >> qexists_tac `{co; bo; ex}` >>
     simp[] >> qexists_tac `\_ v. input v \/ v = ctr` >>
     `(\l. if l = co \/ l = bo \/ l = ex then (\v. input v \/ v = ctr)
           else pending l) =
      (\l v. if l = co \/ l = bo \/ l = ex then input v \/ v = ctr
            else pending l v)` by (simp[FUN_EQ_THM] >> rw[]) >>
     simp[]) >>
  `peak_copy_assignment allowed pending input input a p` by
    (irule peak_copy_assignment_same_code >> simp[Abbr `p`]) >>
  conj_tac >- metis_tac[peak_copy_assignment_compose] >>
  rpt strip_tac >>
  `label_external p lbl` by
    (fs[label_external_def, compiler_labels_future_def] >>
     metis_tac[DECIDE ``n + 3 <= k ==> n <= k``]) >>
  `lbl <> co /\ lbl <> bo /\ lbl <> ex` by
    (fs[SUBSET_DEF, label_external_def] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality peak_copy_assignment_loop:
  (!allowed pending ctr.
     peak_copy_assignment_action allowed pending []
       (\v. input v \/ v = ctr)
       (\done v. (input v \/ v = ctr) \/ done = Var v) (test ctr)) /\
  (!allowed pending ctr.
     peak_copy_assignment_action allowed pending []
       (\v. input v \/ v = ctr) (\_ v. input v \/ v = ctr) (copy_body ctr)) /\
  (!allowed pending vars ex. (!v. input v ==> pending ex v) ==>
     peak_copy_assignment_action allowed pending [ex] vars (\_. input) (close ex)) ==>
  peak_copy_assignment_action allowed pending [] input (\_. input)
    (do co <- fresh_label cs; bo <- fresh_label bs; ex <- fresh_label es;
        c <- fresh_var;
        emit_inst ASSIGN [Lit 0w] [c];
        emit_inst JMP [Label co] [];
        new_block co;
        done <- test c;
        emit_inst JNZ [done; Label ex; Label bo] [];
        new_block bo;
        copy_body c;
        next <- emit_op ADD [Var c; Lit 1w];
        emit_inst ASSIGN [next] [c];
        emit_inst JMP [Label co] [];
        close ex
     od)
Proof
  strip_tac >> ho_match_mp_tac peak_copy_assignment_reserve_loop >> rpt strip_tac >>
  irule peak_copy_assignment_inst_ignore >>
  simp[loweringCallBudgetHistoryTheory.extend_window_targets_def, mk_inst_def] >>
  irule peak_copy_assignment_inst_ignore >>
  simp[loweringCallBudgetHistoryTheory.extend_window_targets_def, mk_inst_def,
       get_successors_def, get_label_def, is_terminator_def, ETA_AX] >>
  irule peak_copy_assignment_open_ignore >> simp[] >>
  irule peak_copy_assignment_keep_bind >>
  qexists_tac `\done v. (input v \/ v = c) \/ done = Var v` >>
  simp[] >> gen_tac >>
  irule peak_copy_assignment_inst_ignore >>
  simp[loweringCallBudgetHistoryTheory.extend_window_targets_def, mk_inst_def,
       get_successors_def, get_label_def, is_terminator_def, ETA_AX] >>
  conj_tac >- metis_tac[] >>
  irule peak_copy_assignment_open_ignore >> simp[] >>
  irule (SIMP_RULE (srw_ss()) [APPEND]
    (Q.INST [`left` |-> `[] : string list`] peak_copy_assignment_action_ignore)) >>
  qexists_tac `\v. input v \/ v = c` >> simp[] >>
  irule peak_copy_assignment_op_bind >> simp[] >> gen_tac >>
  irule peak_copy_assignment_inst_ignore >>
  simp[loweringCallBudgetHistoryTheory.extend_window_targets_def, mk_inst_def] >>
  irule peak_copy_assignment_inst_ignore >>
  simp[loweringCallBudgetHistoryTheory.extend_window_targets_def, mk_inst_def,
       get_successors_def, get_label_def, is_terminator_def, ETA_AX]
QED

Triviality peak_copy_assignment_close_block:
  (!v. input v ==> pending ex v) ==>
  peak_copy_assignment_action allowed pending [ex] vars (\_. input) (new_block ex) /\
  peak_copy_assignment_action allowed pending [ex] vars (\_. input)
    (comp_ignore_bind (new_block ex) (comp_return ()))
Proof
  strip_tac >> conj_tac
  >- (irule peak_copy_assignment_action_weaken >>
      qexists_tac `\_. pending ex` >> simp[peak_copy_assignment_open_block]) >>
  irule peak_copy_assignment_open_ignore >> simp[] >>
  irule peak_copy_assignment_action_weaken >>
  qexists_tac `\_. pending ex` >> simp[]
QED

Triviality peak_copy_assignment_keep_ignore:
  peak_copy_assignment_action allowed pending [] input (\_. input) m /\
  peak_copy_assignment_action allowed pending opened input output next ==>
  peak_copy_assignment_action allowed pending opened input output (comp_ignore_bind m next)
Proof
  metis_tac[peak_copy_assignment_action_ignore, APPEND, LIST_TO_SET, DISJOINT_EMPTY]
QED

Triviality peak_copy_assignment_void_ignore:
  (!v. MEM (Var v) ops ==> input v) /\
  opc <> JMP /\ opc <> JNZ /\ opc <> DJMP /\
  peak_copy_assignment_action allowed pending opened input output next ==>
  peak_copy_assignment_action allowed pending opened input output
    (comp_ignore_bind (emit_void opc ops) next)
Proof
  strip_tac >> irule peak_copy_assignment_keep_ignore >>
  simp[] >> irule peak_copy_assignment_emit_void >> metis_tac[]
QED

Triviality peak_copy_assignment_void_output:
  (!v. MEM (Var v) ops ==> input v) /\
  opc <> JMP /\ opc <> JNZ /\ opc <> DJMP /\
  (!v. output v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input (\_. output)
    (emit_void opc ops)
Proof
  strip_tac >> irule peak_copy_assignment_action_weaken >>
  qexists_tac `\_. input` >> simp[] >>
  irule peak_copy_assignment_emit_void >> metis_tac[]
QED

Triviality peak_copy_assignment_let_operand:
  (!v. x = Var v ==> input v) /\
  (!v. output v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input
    (\y v. output v \/ y = Var v) (comp_return x)
Proof
  simp[peak_copy_assignment_action_def, comp_return_def, LET_THM] >>
  rpt strip_tac >> irule peak_copy_assignment_weaken_output >>
  qexists_tac `input` >> simp[peak_copy_assignment_same_code] >> metis_tac[]
QED

Triviality peak_copy_assignment_offset:
  (!v. addr = Var v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input
    (\x v. input v \/ x = Var v) (compile_with_byte_offset addr off)
Proof
  rw[compile_with_byte_offset_def]
  >- (irule peak_copy_assignment_let_operand >> simp[]) >>
  irule peak_copy_assignment_action_op >> simp[]
QED

Triviality peak_copy_assignment_offset_bind:
  (!v. addr = Var v ==> input v) /\
  (!x. peak_copy_assignment_action allowed pending opened
    (\v. input v \/ x = Var v) output (next x)) ==>
  peak_copy_assignment_action allowed pending opened input output
    (comp_bind (compile_with_byte_offset addr off) next)
Proof
  strip_tac >> irule peak_copy_assignment_keep_bind >>
  qexists_tac `\x v. input v \/ x = Var v` >>
  simp[] >> irule peak_copy_assignment_offset >> simp[]
QED

Triviality peak_copy_assignment_copy_memory:
  (!v. dst = Var v \/ src = Var v ==> input v) /\
  (!v. output v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input (\_. output)
    (compile_copy_memory dst src n)
Proof
  Cases_on `n` >> simp[compile_copy_memory_def] >> strip_tac
  >- (irule peak_copy_assignment_action_weaken >>
      qexists_tac `\_. input` >> simp[]) >>
  irule peak_copy_assignment_void_output >> simp[] >> metis_tac[]
QED

Triviality peak_copy_assignment_copy_memory_dynamic:
  (!v. dst = Var v \/ src = Var v \/ sz = Var v ==> input v) /\
  (!v. output v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input (\_. output)
    (compile_copy_memory_dynamic dst src sz)
Proof
  simp[compile_copy_memory_dynamic_def] >> strip_tac >>
  irule peak_copy_assignment_void_output >> simp[] >> metis_tac[]
QED

Triviality peak_copy_assignment_bytestring:
  (!v. dst = Var v \/ src = Var v ==> input v) /\
  (!v. output v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input (\_. output)
    (compile_store_bytestring src dst)
Proof
  simp[compile_store_bytestring_def, compile_bytestring_copy_len_def,
       comp_bind_assoc] >> strip_tac >>
  ntac 5 (irule peak_copy_assignment_op_bind >> simp[] >>
          rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac) >>
  irule peak_copy_assignment_void_output >> simp[EQ_SYM_EQ] >> metis_tac[]
QED

Triviality peak_copy_assignment_op_output:
  (!v. MEM (Var v) ops ==> input v) /\
  opc <> JMP /\ opc <> JNZ /\ opc <> DJMP /\
  (!v. output v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input
    (\x v. output v \/ x = Var v) (emit_op opc ops)
Proof
  strip_tac >> irule peak_copy_assignment_action_weaken >>
  qexists_tac `\x v. input v \/ x = Var v` >>
  conj_tac >- metis_tac[] >>
  irule peak_copy_assignment_action_op >> simp[]
QED

Triviality peak_copy_assignment_forget:
  peak_copy_assignment_action allowed pending [] input (\_. input) m /\
  (!v. output v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input (\_. output) m
Proof
  strip_tac >> irule peak_copy_assignment_action_weaken >>
  qexists_tac `\_. input` >> simp[]
QED

Triviality peak_copy_assignment_loop_test:
  (!v. nwords = Var v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] (\v. input v \/ v = ctr)
    (\done v. (input v \/ v = ctr) \/ done = Var v)
    (do less <- emit_op LT [Var ctr; nwords]; emit_op ISZERO [less] od)
Proof
  strip_tac >> irule peak_copy_assignment_op_bind >>
  simp[] >> conj_tac >- metis_tac[] >>
  gen_tac >>
  irule (BETA_RULE (Q.INST
    [`output` |-> `\v. input v \/ v = ctr`,
     `input` |-> `\v. (input v \/ v = ctr) \/ x = Var v`]
    peak_copy_assignment_op_output)) >> simp[] >> metis_tac[]
QED

Theorem peak_copy_action_bind[local]:
  peak_copy_action m /\ (!x. peak_copy_action (f x)) ==>
  peak_copy_action (comp_bind m f)
Proof
  simp[peak_copy_action_def] >> rpt strip_tac >>
  Cases_on `m a` >> fs[comp_bind_def] >>
  rename1 `m a = (x,b)` >>
  `peak_copy_step a b` by metis_tac[pairTheory.SND] >>
  irule peak_copy_step_compose >> qexists_tac `b` >> simp[] >>
  metis_tac[peak_copy_step_def, peak_emit_step_def]
QED

Theorem peak_copy_action_ignore_bind[local]:
  peak_copy_action m /\ peak_copy_action n ==>
  peak_copy_action (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, peak_copy_action_bind]
QED

Theorem peak_copy_actions[local,simp]:
  peak_copy_action (comp_return x) /\
  peak_copy_action (emit_op ADD ops) /\ peak_copy_action (emit_op MLOAD ops) /\
  peak_copy_action (emit_op AND ops) /\ peak_copy_action (emit_op NOT ops) /\
  peak_copy_action (emit_op LT ops) /\ peak_copy_action (emit_op ISZERO ops) /\
  peak_copy_action (emit_op MUL ops) /\ peak_copy_action (emit_op GT ops) /\
  peak_copy_action (emit_void MCOPY ops) /\ peak_copy_action (emit_void MSTORE ops) /\
  peak_copy_action (emit_void ASSERT ops) /\ peak_copy_action (emit_void INVALID [])
Proof
  simp[peak_copy_action_def, comp_return_def, peak_region_interfaces_refl,
       peak_copy_emit_ordinary] >>
  rpt strip_tac >> rewrite_tac[peak_copy_emit_void_alt] >>
  qabbrev_tac `b = SND (emit_inst INVALID [] [] a)` >>
  `SND (emit_inst INVALID [] [] a) = b` by simp[Abbr `b`] >>
  drule peak_copy_emit_inst_data >> strip_tac >>
  simp[peak_copy_closed, peak_copy_open_def, mk_inst_def, get_successors_def,
       is_terminator_def] >>
  simp[Abbr `b`, peak_emit_step_emit_helpers, mk_inst_def,
       get_successors_def, is_terminator_def]
QED

Theorem peak_copy_basic_actions[local,simp]:
  peak_copy_action (compile_copy_memory dst src n) /\
  peak_copy_action (compile_copy_memory_dynamic dst src sz) /\
  peak_copy_action (compile_with_byte_offset addr off) /\
  peak_copy_action (compile_store_bytestring src dst)
Proof
  conj_tac >- (Cases_on `n` >> simp[compile_copy_memory_def]) >>
  simp[compile_copy_memory_dynamic_def, compile_with_byte_offset_def] >>
  conj_tac >- (IF_CASES_TAC >> simp[]) >>
  rewrite_tac[compile_store_bytestring_def, compile_bytestring_copy_len_def] >>
  rpt (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
       simp[] >> rpt gen_tac)
QED

Theorem peak_copy_closed_preserves_external[local]:
  peak_copy_step a b /\ label_external a lbl ==> label_external b lbl
Proof
  simp[peak_copy_step_def, peak_emit_step_def, label_external_def] >> strip_tac >>
  drule peak_bound_labels_append >> strip_tac >>
  imp_res_tac compiler_labels_future_antimono >>
  fs[SUBSET_DEF, EVERY_MEM] >> metis_tac[]
QED

(* During a loop, [opened] records the labels bound by this fragment.
   [pending] remains available to bind after it. *)
Definition peak_copy_stage_def[local]:
  peak_copy_stage floor allowed pending opened empty m <=>
    !a. compile_state_ok a /\ floor <= a.cs_next_var /\
        EVERY (label_external a) (opened ++ pending) ==>
      let b = SND (m a) in
        peak_copy_open floor allowed a b /\
        EVERY (label_external b) pending /\
        EVERY (\lbl. lbl IN set (added_labels a b)) opened /\
        (empty ==> b.cs_current_insts = [])
End

Theorem peak_copy_stage_bind_result[local]:
  peak_copy_stage floor allowed (opened2 ++ pending) opened1 F m /\
  (!a. P (FST (m a))) /\
  (!x. P x ==> peak_copy_stage floor allowed pending opened2 empty (f x)) ==>
  peak_copy_stage floor allowed pending (opened1 ++ opened2) empty (comp_bind m f)
Proof
  simp[peak_copy_stage_def, EVERY_APPEND] >> rpt strip_tac >>
  Cases_on `m a` >> fs[comp_bind_def] >>
  rename1 `m a = (x,b)` >>
  qpat_x_assum `!a. _ ==> _` (qspec_then `a` mp_tac) >> simp[] >> strip_tac >>
  `compile_state_ok b /\ floor <= b.cs_next_var /\ cs_extends a b` by
    fs[peak_copy_open_def, peak_emit_step_def] >>
  `P x` by metis_tac[pairTheory.FST] >>
  qpat_x_assum `!x. P x ==> _` (qspec_then `x` mp_tac) >>
  simp[] >> disch_then (qspec_then `b` mp_tac) >> simp[] >> strip_tac
  >- metis_tac[peak_copy_open_compose] >>
  `cs_extends b (SND (f x b))` by fs[peak_copy_open_def, peak_emit_step_def] >>
  drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_copy_stage_bind[local]:
  peak_copy_stage floor allowed (opened2 ++ pending) opened1 F m /\
  (!x. peak_copy_stage floor allowed pending opened2 empty (f x)) ==>
  peak_copy_stage floor allowed pending (opened1 ++ opened2) empty (comp_bind m f)
Proof
  strip_tac >> irule peak_copy_stage_bind_result >> simp[] >>
  qexists_tac `\_. T` >> simp[]
QED

Theorem peak_copy_stage_keep_bind[local]:
  peak_copy_stage floor allowed (opened ++ pending) [] F m /\
  (!x. peak_copy_stage floor allowed pending opened empty (f x)) ==>
  peak_copy_stage floor allowed pending opened empty (comp_bind m f)
Proof
  metis_tac[peak_copy_stage_bind, APPEND]
QED

Theorem peak_copy_stage_keep_ignore[local]:
  peak_copy_stage floor allowed (opened ++ pending) [] F m /\
  peak_copy_stage floor allowed pending opened empty n ==>
  peak_copy_stage floor allowed pending opened empty (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, peak_copy_stage_keep_bind]
QED

Theorem peak_copy_stage_lift[local]:
  peak_copy_action m ==> peak_copy_stage floor allowed pending [] F m
Proof
  simp[peak_copy_action_def, peak_copy_stage_def] >> rpt strip_tac
  >- (irule peak_copy_open_weaken >> qexistsl_tac [`{}`, `a.cs_next_var`] >>
      fs[peak_copy_closed]) >>
  fs[EVERY_MEM] >> metis_tac[peak_copy_closed_preserves_external]
QED

Theorem peak_copy_stage_inst[local]:
  ~MEM opc [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
            INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI] /\
  EVERY (\v. ?n. floor <= n /\ v = STRING #"%" (toString n)) outs /\
  EVERY (\l. l IN allowed) (get_successors (mk_inst 0 opc ops outs)) ==>
  peak_copy_stage floor allowed pending [] F (emit_inst opc ops outs)
Proof
  strip_tac >> simp[peak_copy_stage_def] >> rpt strip_tac >>
  qabbrev_tac `b = SND (emit_inst opc ops outs a)` >>
  `SND (emit_inst opc ops outs a) = b` by simp[Abbr `b`] >>
  drule peak_copy_emit_inst_data >> strip_tac >>
  `EVERY (\l. l IN allowed) (get_successors (mk_inst 0 opc ops []))` by
    fs[get_successors_def, mk_inst_def] >>
  `peak_emit_step allowed a b` by simp[Abbr `b`, peak_emit_step_emit_helpers] >>
  fs[peak_copy_open_def, get_successors_def, mk_inst_def,
     EVERY_MEM, label_external_def]
QED

Theorem peak_copy_stage_branch_ops[local]:
  (floor <= n ==>
    peak_copy_stage floor allowed pending [] F
      (emit_inst ASSIGN [src] [STRING #"%" (toString n)])) /\
  (co IN allowed ==>
    peak_copy_stage floor allowed pending [] F (emit_inst JMP [Label co] [])) /\
  (ex IN allowed /\ bo IN allowed /\ get_label opnd = NONE ==>
    peak_copy_stage floor allowed pending [] F
      (emit_inst JNZ [opnd; Label ex; Label bo] []))
Proof
  rpt conj_tac >> strip_tac >> irule peak_copy_stage_inst >>
  simp[get_successors_def, mk_inst_def, is_terminator_def, get_label_def] >>
  metis_tac[]
QED

Theorem peak_copy_stage_new_block[local]:
  lbl IN allowed /\ ~MEM lbl pending ==>
  peak_copy_stage floor allowed pending [lbl] empty (new_block lbl)
Proof
  simp[peak_copy_stage_def] >> rpt strip_tac >>
  Cases_on `new_block lbl a` >> fs[] >>
  rename1 `new_block lbl a = (x,b)` >>
  `peak_emit_step allowed a b` by metis_tac[peak_emit_step_new_block] >>
  `all_blocks b = all_blocks a ++
      [<|bb_label := lbl; bb_instructions := []|>]` by
    metis_tac[peak_new_block_stream, pairTheory.SND] >>
  `added_labels a b = [lbl]` by
    (irule peak_added_labels_from_stream >> simp[MAP_APPEND]) >>
  `state_insts b = state_insts a` by simp[state_insts_def, MAP_APPEND, FLAT_APPEND] >>
  `b.cs_current_insts = [] /\ b.cs_next_var = a.cs_next_var` by
    gvs[new_block_def] >>
  simp[peak_copy_open_def, added_insts_def] >>
  drule_all compile_state_ok_new_block >> strip_tac >>
  fs[EVERY_MEM, label_external_def] >> metis_tac[]
QED

Theorem peak_copy_stage_open_ignore[local]:
  lbl IN allowed /\ ~MEM lbl (opened ++ pending) /\
  peak_copy_stage floor allowed pending opened empty m ==>
  peak_copy_stage floor allowed pending (lbl::opened) empty
    (comp_ignore_bind (new_block lbl) m)
Proof
  strip_tac >> simp[comp_ignore_bind_def] >>
  irule (SIMP_RULE bool_ss [APPEND]
    (Q.INST [`opened1` |-> `[lbl]`] peak_copy_stage_bind)) >>
  simp[peak_copy_stage_new_block]
QED

Theorem peak_copy_stage_end[local]:
  lbl IN allowed ==>
  peak_copy_stage floor allowed [] [lbl] T
    (comp_bind (new_block lbl) (\_. comp_return ())) /\
  peak_copy_stage floor allowed [] [lbl] T
    (comp_ignore_bind (new_block lbl) (comp_return ()))
Proof
  simp[comp_ignore_bind_def, peak_copy_stage_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `peak_copy_stage floor allowed [] [lbl] T (new_block lbl)` by
    simp[peak_copy_stage_new_block] >>
  fs[peak_copy_stage_def] >>
  first_x_assum (qspec_then `a` mp_tac) >>
  Cases_on `new_block lbl a` >> simp[comp_bind_def, comp_return_def]
QED

Theorem peak_copy_emit_op_var[local]:
  get_label (FST (emit_op opc ops a)) = NONE
Proof
  simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_id_def, fresh_var_def, emit_def, get_label_def]
QED

Theorem peak_copy_stage_iszero_bind[local]:
  (!o'. get_label o' = NONE ==>
      peak_copy_stage floor allowed pending opened empty (f o')) ==>
  peak_copy_stage floor allowed pending opened empty (comp_bind (emit_op ISZERO ops) f)
Proof
  strip_tac >>
  irule (SIMP_RULE bool_ss [APPEND]
      (Q.INST [`opened1` |-> `[]`] peak_copy_stage_bind_result)) >>
  simp[peak_copy_stage_lift] >>
  qexists_tac `\o'. get_label o' = NONE` >> simp[peak_copy_emit_op_var]
QED

(* Both array slow paths share this template, differing only in the label
   suffixes, source/destination data operands, and length operand. *)
Definition peak_typed_loop_body_def[local]:
  peak_typed_loop_body co bo ex counter len dst src ds ss m =
    do emit_inst ASSIGN [Lit 0w] [counter];
       emit_inst JMP [Label co] [];
       new_block co;
       lt_op <- emit_op LT [Var counter; len];
       done_op <- emit_op ISZERO [lt_op];
       emit_inst JNZ [done_op; Label ex; Label bo] [];
       new_block bo;
       src_off <- emit_op MUL [Var counter; Lit (n2w ss)];
       dst_off <- emit_op MUL [Var counter; Lit (n2w ds)];
       src_elem <- emit_op ADD [src; src_off];
       dst_elem <- emit_op ADD [dst; dst_off];
       m dst_elem src_elem;
       new_ctr <- emit_op ADD [Var counter; Lit 1w];
       emit_inst ASSIGN [new_ctr] [counter];
       emit_inst JMP [Label co] [];
       _ <- new_block ex;
       return ()
    od
End

Theorem peak_typed_loop_body_stage[local]:
  co <> bo /\ co <> ex /\ bo <> ex /\ floor <= n /\
  (!d s. peak_copy_action (m d s)) ==>
  peak_copy_stage floor {co; bo; ex} [] [co; bo; ex] T
    (peak_typed_loop_body co bo ex (STRING #"%" (toString n)) len dst src ds ss m)
Proof
  strip_tac >> rewrite_tac[peak_typed_loop_body_def] >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_branch_ops] >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_branch_ops] >>
  irule peak_copy_stage_open_ignore >> simp[] >>
  irule peak_copy_stage_keep_bind >> simp[peak_copy_stage_lift] >> gen_tac >>
  irule peak_copy_stage_iszero_bind >> rpt strip_tac >> simp[] >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_branch_ops] >>
  irule peak_copy_stage_open_ignore >> simp[] >>
  rpt (irule peak_copy_stage_keep_bind >> simp[peak_copy_stage_lift] >> gen_tac) >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_lift] >>
  irule peak_copy_stage_keep_bind >> simp[peak_copy_stage_lift] >> gen_tac >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_branch_ops] >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_branch_ops] >>
  simp[peak_copy_stage_end]
QED

Theorem peak_copy_scope_end[local]:
  peak_copy_open a.cs_next_var allowed a b /\
  allowed SUBSET set (added_labels a b) /\
  allowed SUBSET compiler_labels_future a.cs_next_label /\
  b.cs_current_insts = [] ==>
  peak_copy_step a b
Proof
  simp[peak_copy_closed, peak_copy_suffix_def, peak_copy_open_def] >> strip_tac >>
  `cs_extends a b /\ compile_state_ok b` by fs[peak_emit_step_def] >>
  drule peak_bound_labels_append >> strip_tac >>
  `allowed SUBSET (compiler_labels_future a.cs_next_label DIFF
                    compiler_labels_future b.cs_next_label)` by
    (fs[compile_state_ok_def, SUBSET_DEF, IN_DISJOINT] >> metis_tac[]) >>
  `peak_emit_step {} a b` by
    (irule peak_emit_step_discharge >> qexists_tac `allowed` >> simp[]) >>
  simp[] >> fs[EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_typed_loop_from_reserved[local]:
  peak_copy_open a.cs_next_var {co; bo; ex} a p /\
  {co; bo; ex} SUBSET compiler_labels_future a.cs_next_label /\
  label_external p co /\ label_external p bo /\ label_external p ex /\
  co <> bo /\ co <> ex /\ bo <> ex /\ a.cs_next_var <= n /\
  (!d s. peak_copy_action (m d s)) ==>
  peak_copy_step a
    (SND (peak_typed_loop_body co bo ex (STRING #"%" (toString n)) len dst src ds ss m p))
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `SND (f p)` >>
  `peak_copy_stage a.cs_next_var {co; bo; ex} [] [co; bo; ex] T f` by
    (simp[Abbr `f`] >> irule peak_typed_loop_body_stage >> simp[]) >>
  qpat_x_assum `peak_copy_stage _ _ _ _ _ _`
    (qspec_then `p` mp_tac o REWRITE_RULE [peak_copy_stage_def]) >>
  `compile_state_ok p /\ a.cs_next_var <= p.cs_next_var /\ cs_extends a p` by
    fs[peak_copy_open_def, peak_emit_step_def] >>
  simp[] >> strip_tac >>
  qabbrev_tac `b = SND (f p)` >>
  `cs_extends p b` by fs[peak_copy_open_def, peak_emit_step_def] >>
  irule peak_copy_scope_end >> simp[] >> qexists_tac `{co; bo; ex}` >> simp[] >>
  `peak_copy_open a.cs_next_var {co; bo; ex} a b` by
    metis_tac[peak_copy_open_compose] >>
  drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
  simp[INSERT_SUBSET]
QED

Definition peak_typed_loop_def[local]:
  peak_typed_loop cs bs es len dst src ds ss m =
    do co <- fresh_label cs;
       bo <- fresh_label bs;
       ex <- fresh_label es;
       counter <- fresh_var;
       peak_typed_loop_body co bo ex counter len dst src ds ss m
    od
End

Theorem peak_typed_loop_action[local]:
  (!d s. peak_copy_action (m d s)) ==>
  peak_copy_action (peak_typed_loop cs bs es len dst src ds ss m)
Proof
  strip_tac >> simp[peak_copy_action_def, peak_typed_loop_def, comp_bind_def,
       fresh_label_def, fresh_var_def] >> rpt strip_tac >>
  irule peak_typed_loop_from_reserved >> simp[] >>
  qmatch_goalsub_abbrev_tac `peak_copy_open _ _ a p` >>
  `!allowed. peak_copy_open a.cs_next_var allowed a p` by
    (gen_tac >>
     `peak_emit_step allowed a p` by
       (irule peak_emit_step_unchanged_code >> simp[Abbr `p`] >>
        fs[compile_state_ok_def, bound_labels_def, IN_DISJOINT, compiler_labels_future_def] >>
        metis_tac[DECIDE ``a + 3 <= b ==> a <= b``]) >>
     `state_insts p = state_insts a` by simp[Abbr `p`, state_insts_def, all_blocks_def] >>
     `added_insts a p = []` by simp[added_insts_def] >>
     simp[peak_copy_open_def, Abbr `p`]) >>
  `!nm k. a.cs_next_label <= k ==> fresh_label_output nm k NOTIN bound_labels a` by
    (fs[compile_state_ok_def, IN_DISJOINT] >> metis_tac[fresh_label_output_in_future]) >>
  fs[Abbr `p`, label_external_def, bound_labels_def, INSERT_SUBSET,
     fresh_label_output_in_future] >>
  rpt strip_tac >> drule fresh_label_output_inj >> simp[]
QED

Triviality peak_typed_loop_assignment:
  (!v. len = Var v \/ dst = Var v \/ src = Var v ==> input v) /\
  (!allowed pending avail d s.
     (!v. d = Var v \/ s = Var v ==> avail v) ==>
     peak_copy_assignment_action allowed pending [] avail (\_. avail) (m d s)) ==>
  peak_copy_assignment_action allowed pending [] input (\_. input)
    (peak_typed_loop cs bs es len dst src ds ss m)
Proof
  strip_tac >>
  `peak_typed_loop cs bs es len dst src ds ss m =
    (do co <- fresh_label cs; bo <- fresh_label bs; ex <- fresh_label es;
        c <- fresh_var;
        emit_inst ASSIGN [Lit 0w] [c];
        emit_inst JMP [Label co] [];
        new_block co;
        done <- (do less <- emit_op LT [Var c; len]; emit_op ISZERO [less] od);
        emit_inst JNZ [done; Label ex; Label bo] [];
        new_block bo;
        (do src_off <- emit_op MUL [Var c; Lit (n2w ss)];
            dst_off <- emit_op MUL [Var c; Lit (n2w ds)];
            src_elem <- emit_op ADD [src; src_off];
            dst_elem <- emit_op ADD [dst; dst_off];
            m dst_elem src_elem
         od);
        next <- emit_op ADD [Var c; Lit 1w];
        emit_inst ASSIGN [next] [c];
        emit_inst JMP [Label co] [];
        new_block ex;
        return ()
     od)` by
    simp[peak_typed_loop_def, peak_typed_loop_body_def, comp_ignore_bind_def,
         comp_bind_assoc] >>
  pop_assum SUBST1_TAC >> ho_match_mp_tac peak_copy_assignment_loop >>
  conj_tac >- (rpt gen_tac >> irule peak_copy_assignment_loop_test >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >>
      ntac 4 (irule peak_copy_assignment_op_bind >> simp[] >>
              rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac) >>
      irule peak_copy_assignment_forget >> simp[] >>
      first_x_assum irule >> metis_tac[]) >>
  rpt strip_tac >> metis_tac[peak_copy_assignment_close_block]
QED

Theorem peak_typed_copy_family[local]:
  (!cenv dst dty src sty. peak_copy_action (compile_store_memory_typed cenv dst dty src sty)) /\
  (!cenv dst src dtys stys doff soff.
    peak_copy_action (compile_typed_copy_fields cenv dst src dtys stys doff soff)) /\
  (!cenv dst dty src sty n. peak_copy_action (compile_copy_sarray_typed cenv dst dty src sty n)) /\
  (!cenv dst dty cap src sty.
    peak_copy_action (compile_copy_dynarray_typed cenv dst dty cap src sty)) /\
  (!cenv dst src dfs sfs doff soff.
    peak_copy_action (compile_struct_typed_copy cenv dst src dfs sfs doff soff))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[Once compile_store_memory_typed_def]
  >- simp[Once compile_store_memory_typed_def]
  >- suspend "fields"
  >- suspend "sarray"
  >- suspend "dynarray"
  >- simp[Once compile_store_memory_typed_def]
  >> suspend "struct"
QED

Resume peak_typed_copy_family[dispatch]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  rpt IF_CASES_TAC >> simp[peak_copy_action_bind] >>
  Cases_on `dty` >> Cases_on `sty` >> gvs[] >>
  Cases_on `b` >> Cases_on `b'` >> gvs[]
QED

Resume peak_typed_copy_family[fields]:
  rpt gen_tac >> strip_tac >>
  simp[Once compile_store_memory_typed_def] >>
  rpt (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
       simp[] >> rpt gen_tac) >> simp[]
QED

Resume peak_typed_copy_family[sarray]:
  rpt gen_tac >> strip_tac >>
  simp[Once compile_store_memory_typed_def] >> IF_CASES_TAC >> simp[] >>
  ho_match_mp_tac (REWRITE_RULE [peak_typed_loop_def, peak_typed_loop_body_def]
                                 peak_typed_loop_action) >>
  rpt gen_tac >> first_x_assum irule >> gvs[]
QED

Resume peak_typed_copy_family[dynarray]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  rpt (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
       simp[] >> rpt gen_tac) >>
  IF_CASES_TAC
  >- simp[peak_copy_action_bind] >>
  ho_match_mp_tac (REWRITE_RULE [peak_typed_loop_def, peak_typed_loop_body_def]
                                 peak_typed_loop_action) >>
  rpt gen_tac >> first_x_assum irule >> gvs[]
QED

Resume peak_typed_copy_family[struct]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  Cases_on `ALOOKUP sfs name` >> gvs[]
  >- (rpt (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
           simp[] >> rpt gen_tac) >> simp[]) >>
  rename1 `SOME pair` >> PairCases_on `pair` >> gvs[] >>
  rpt (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
       simp[] >> rpt gen_tac) >> simp[]
QED

Finalise peak_typed_copy_family[local]

Theorem peak_typed_copy_assignment_family[local]:
  (!ce dst dt src st input allowed pending.
     (!v. dst = Var v \/ src = Var v ==> input v) ==>
     peak_copy_assignment_action allowed pending [] input (\_. input)
       (compile_store_memory_typed ce dst dt src st)) /\
  (!ce dst src dts sts doff soff input allowed pending.
     (!v. dst = Var v \/ src = Var v ==> input v) ==>
     peak_copy_assignment_action allowed pending [] input (\_. input)
       (compile_typed_copy_fields ce dst src dts sts doff soff)) /\
  (!ce dst dt src st n input allowed pending.
     (!v. dst = Var v \/ src = Var v ==> input v) ==>
     peak_copy_assignment_action allowed pending [] input (\_. input)
       (compile_copy_sarray_typed ce dst dt src st n)) /\
  (!ce dst dt cap src st input allowed pending.
     (!v. dst = Var v \/ src = Var v ==> input v) ==>
     peak_copy_assignment_action allowed pending [] input (\_. input)
       (compile_copy_dynarray_typed ce dst dt cap src st)) /\
  (!ce dst src dfs sfs doff soff input allowed pending.
     (!v. dst = Var v \/ src = Var v ==> input v) ==>
     peak_copy_assignment_action allowed pending [] input (\_. input)
       (compile_struct_typed_copy ce dst src dfs sfs doff soff))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[Once compile_store_memory_typed_def]
  >- simp[Once compile_store_memory_typed_def]
  >- suspend "fields"
  >- suspend "sarray"
  >- suspend "dynarray"
  >- simp[Once compile_store_memory_typed_def]
  >> suspend "struct"
QED

Resume peak_typed_copy_assignment_family[dispatch]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  rpt gen_tac >> strip_tac >> rpt IF_CASES_TAC >> gvs[peak_copy_assignment_emit_void]
  >- (irule peak_copy_assignment_op_bind >> simp[] >>
      rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac >>
      irule peak_copy_assignment_void_output >> simp[] >> metis_tac[])
  >- (irule peak_copy_assignment_bytestring >> metis_tac[]) >>
  Cases_on `dt` >> Cases_on `st` >> gvs[] >>
  TRY (Cases_on `b` >> Cases_on `b'` >> gvs[]) >>
  TRY (irule peak_copy_assignment_copy_memory >> simp[]) >>
  metis_tac[]
QED

Resume peak_typed_copy_assignment_family[fields]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  rpt gen_tac >> strip_tac >>
  ntac 2 (irule peak_copy_assignment_offset_bind >> simp[] >>
          rpt (conj_tac >- metis_tac[]) >> gen_tac) >>
  irule peak_copy_assignment_keep_ignore >> conj_tac
  >- (first_x_assum irule >> metis_tac[]) >>
  irule peak_copy_assignment_forget >> simp[] >>
  first_x_assum irule >> metis_tac[]
QED

Resume peak_typed_copy_assignment_family[sarray]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[]
  >- (irule peak_copy_assignment_copy_memory >> metis_tac[]) >>
  ho_match_mp_tac (REWRITE_RULE [peak_typed_loop_def, peak_typed_loop_body_def]
      peak_typed_loop_assignment) >>
  simp[] >> metis_tac[]
QED

Resume peak_typed_copy_assignment_family[dynarray]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  rpt gen_tac >> strip_tac >>
  rpt (FIRST [irule peak_copy_assignment_op_bind,
              irule peak_copy_assignment_void_ignore] >>
       simp[] >> rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> rpt gen_tac) >>
  IF_CASES_TAC
  >- (simp[] >> irule peak_copy_assignment_op_bind >> simp[] >>
      rpt gen_tac >> irule peak_copy_assignment_copy_memory_dynamic >>
      simp[] >> metis_tac[]) >>
  simp[] >> irule peak_copy_assignment_forget >> simp[] >>
  ho_match_mp_tac (REWRITE_RULE [peak_typed_loop_def, peak_typed_loop_body_def]
      peak_typed_loop_assignment) >>
  simp[] >> metis_tac[]
QED

Resume peak_typed_copy_assignment_family[struct]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  Cases_on `ALOOKUP sfs name` >> gvs[]
  >- (rpt gen_tac >> strip_tac >>
      ntac 2 (irule peak_copy_assignment_offset_bind >> simp[] >>
              rpt (conj_tac >- metis_tac[]) >> gen_tac) >>
      irule peak_copy_assignment_keep_ignore >> conj_tac
      >- (first_x_assum irule >> metis_tac[]) >>
      irule peak_copy_assignment_forget >> simp[] >>
      first_x_assum irule >> metis_tac[]) >>
  rename1 `SOME pair` >> PairCases_on `pair` >> gvs[] >>
  rpt gen_tac >> strip_tac >>
  ntac 2 (irule peak_copy_assignment_offset_bind >> simp[] >>
          rpt (conj_tac >- metis_tac[]) >> gen_tac) >>
  irule peak_copy_assignment_keep_ignore >> conj_tac
  >- (first_x_assum irule >> metis_tac[]) >>
  irule peak_copy_assignment_forget >> simp[] >>
  first_x_assum irule >> metis_tac[]
QED

Finalise peak_typed_copy_assignment_family[local]

Theorem peak_typed_copy_step:
  compile_state_ok st /\
  compile_store_memory_typed cenv dst dty src sty st = (x,st') ==>
  peak_copy_step st st'
Proof
  strip_tac >>
  `peak_copy_action (compile_store_memory_typed cenv dst dty src sty)` by
    simp[peak_typed_copy_family] >>
  fs[peak_copy_action_def] >> metis_tac[pairTheory.SND]
QED

Theorem peak_copy_nonterminal_actions[local]:
  ~is_terminator opc /\
  ~MEM opc [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
            INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI] ==>
  peak_copy_action (emit_op opc ops) /\ peak_copy_action (emit_void opc ops)
Proof
  strip_tac >>
  `opc <> JMP /\ opc <> JNZ /\ opc <> DJMP` by
    (Cases_on `opc` >> fs[is_terminator_def]) >>
  simp[peak_copy_action_def, peak_copy_emit_void_alt] >>
  conj_tac >> gen_tac >> strip_tac
  >- (qabbrev_tac `b = SND (emit_op opc ops a)` >>
      `SND (emit_op opc ops a) = b` by simp[Abbr `b`] >>
      drule peak_copy_emit_op_data >> strip_tac >>
      simp[peak_copy_closed, peak_copy_open_def, mk_inst_def, get_successors_def] >>
      simp[Abbr `b`, peak_emit_step_emit_helpers, mk_inst_def, get_successors_def] >> fs[]) >>
  qabbrev_tac `b = SND (emit_inst opc ops [] a)` >>
  `SND (emit_inst opc ops [] a) = b` by simp[Abbr `b`] >>
  drule peak_copy_emit_inst_data >> strip_tac >>
  simp[peak_copy_closed, peak_copy_open_def, mk_inst_def, get_successors_def] >>
  simp[Abbr `b`, peak_emit_step_emit_helpers, mk_inst_def, get_successors_def] >> fs[]
QED

Theorem peak_copy_stage_test_bind[local]:
  peak_copy_action m /\ (!a. get_label (FST (m a)) = NONE) /\
  (!o'. get_label o' = NONE ==>
     peak_copy_stage floor allowed pending opened empty (f o')) ==>
  peak_copy_stage floor allowed pending opened empty (comp_bind m f)
Proof
  strip_tac >>
  irule (SIMP_RULE bool_ss [APPEND]
      (Q.INST [`opened1` |-> `[]`] peak_copy_stage_bind_result)) >>
  simp[peak_copy_stage_lift] >>
  qexists_tac `\o'. get_label o' = NONE` >> simp[]
QED

(* Bind all three reserved destinations. Recursive bodies only have to be
   closed copies: the stage rule keeps the exit label external even when
   the body itself creates and binds more labels. *)
Theorem peak_copy_reserved_stage_action[local]:
  (!floor n co bo ex. co <> bo /\ co <> ex /\ bo <> ex /\ floor <= n ==>
    peak_copy_stage floor {co; bo; ex} [] [co; bo; ex] T
      (f co bo ex (STRING #"%" (toString n)))) ==>
  peak_copy_action
    (do co <- fresh_label cs; bo <- fresh_label bs; ex <- fresh_label es;
        counter <- fresh_var; f co bo ex counter
     od)
Proof
  strip_tac >> simp[peak_copy_action_def, comp_bind_def, fresh_label_def,
                    fresh_var_def] >> rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `SND (f co bo ex ctr p)` >>
  `!allowed. peak_copy_open a.cs_next_var allowed a p` by
    (gen_tac >>
     `peak_emit_step allowed a p` by
       (irule peak_emit_step_unchanged_code >> simp[Abbr `p`] >>
        fs[compile_state_ok_def, bound_labels_def, IN_DISJOINT, compiler_labels_future_def] >>
        metis_tac[DECIDE ``a + 3 <= b ==> a <= b``]) >>
     `state_insts p = state_insts a` by simp[Abbr `p`, state_insts_def, all_blocks_def] >>
     `added_insts a p = []` by simp[added_insts_def] >>
     simp[peak_copy_open_def, Abbr `p`]) >>
  `!nm k. a.cs_next_label <= k ==> fresh_label_output nm k NOTIN bound_labels a` by
    (fs[compile_state_ok_def, IN_DISJOINT] >> metis_tac[fresh_label_output_in_future]) >>
  `co <> bo /\ co <> ex /\ bo <> ex` by
    (simp[Abbr `co`, Abbr `bo`, Abbr `ex`] >>
     rpt strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  `bound_labels p = bound_labels a /\ p.cs_next_label = a.cs_next_label + 3` by
    simp[Abbr `p`, bound_labels_def] >>
  `label_external p co /\ label_external p bo /\ label_external p ex` by
    simp[Abbr `co`, Abbr `bo`, Abbr `ex`, label_external_def,
         fresh_label_output_in_future,
         DECIDE ``n <= n + 1 /\ n <= n + 2 /\ ~(n + 3 <= n) /\
                   ~(n + 3 <= n + 1) /\ ~(n + 3 <= n + 2)``] >>
  `peak_copy_stage a.cs_next_var {co; bo; ex} [] [co; bo; ex] T (f co bo ex ctr)` by
    simp[Abbr `ctr`] >>
  `compile_state_ok p /\ a.cs_next_var <= p.cs_next_var /\ cs_extends a p` by
    metis_tac[peak_copy_open_def, peak_emit_step_def] >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `peak_copy_stage _ _ _ _ _ _`
    (qspec_then `p` mp_tac o REWRITE_RULE [peak_copy_stage_def]) >>
  simp[] >> strip_tac >>
  qabbrev_tac `b = SND (f co bo ex ctr p)` >>
  `cs_extends p b` by fs[peak_copy_open_def, peak_emit_step_def] >>
  irule peak_copy_scope_end >> simp[] >> qexists_tac `{co; bo; ex}` >> simp[] >>
  `peak_copy_open a.cs_next_var {co; bo; ex} a b` by
    metis_tac[peak_copy_open_compose] >>
  drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
  simp[INSERT_SUBSET, Abbr `co`, Abbr `bo`, Abbr `ex`, fresh_label_output_in_future]
QED

Theorem peak_copy_scoped_loop_action[local]:
  (!c. peak_copy_action (test c)) /\
  (!c a. get_label (FST (test c a)) = NONE) /\
  (!c. peak_copy_action (copy_body c)) /\
  (!floor allowed ex. ex IN allowed ==>
     peak_copy_stage floor allowed [] [ex] T (close ex)) ==>
  peak_copy_action
    (do co <- fresh_label cs; bo <- fresh_label bs; ex <- fresh_label es;
        c <- fresh_var;
        emit_inst ASSIGN [Lit 0w] [c];
        emit_inst JMP [Label co] [];
        new_block co;
        done <- test c;
        emit_inst JNZ [done; Label ex; Label bo] [];
        new_block bo;
        copy_body c;
        next <- emit_op ADD [Var c; Lit 1w];
        emit_inst ASSIGN [next] [c];
        emit_inst JMP [Label co] [];
        close ex
     od)
Proof
  strip_tac >> ho_match_mp_tac peak_copy_reserved_stage_action >> rpt strip_tac >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_branch_ops] >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_branch_ops] >>
  irule peak_copy_stage_open_ignore >> simp[] >>
  irule peak_copy_stage_test_bind >> rpt strip_tac >> simp[] >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_branch_ops] >>
  irule peak_copy_stage_open_ignore >> simp[] >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_lift] >>
  irule peak_copy_stage_keep_bind >> simp[peak_copy_stage_lift] >> gen_tac >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_branch_ops] >>
  irule peak_copy_stage_keep_ignore >> simp[peak_copy_stage_branch_ops]
QED

Theorem peak_slot_loop_copy_action[local]:
  (!c. peak_copy_action (copy_body c)) ==>
  peak_copy_action
    (do loop <- begin_slot_loop prefix nwords;
        copy_body (FST loop);
        end_slot_loop loop
     od)
Proof
  strip_tac >> rewrite_tac[extend_slot_loop_expand] >>
  ho_match_mp_tac peak_copy_scoped_loop_action >>
  simp[peak_copy_action_bind, peak_copy_stage_end] >>
  rpt gen_tac >> Cases_on `emit_op LT [Var c; nwords] a` >>
  simp[comp_bind_def, peak_copy_emit_op_var]
QED

Triviality peak_slot_loop_copy_assignment:
  (!v. nwords = Var v ==> input v) /\
  (!allowed pending c.
    peak_copy_assignment_action allowed pending [] (\v. input v \/ v = c)
      (\_ v. input v \/ v = c) (copy_body c)) ==>
  peak_copy_assignment_action allowed pending [] input (\_. input)
    (do loop <- begin_slot_loop prefix nwords;
        copy_body (FST loop);
        end_slot_loop loop
     od)
Proof
  strip_tac >> rewrite_tac[extend_slot_loop_expand] >>
  ho_match_mp_tac peak_copy_assignment_loop >> simp[] >>
  conj_tac >- (rpt gen_tac >> irule peak_copy_assignment_loop_test >> metis_tac[]) >>
  metis_tac[peak_copy_assignment_close_block]
QED

Theorem peak_copy_extra_ops[local,simp]:
  peak_copy_action (emit_op EQ ops) /\ peak_copy_action (emit_op SHR ops) /\
  peak_copy_action (emit_op SLOAD ops) /\ peak_copy_action (emit_op TLOAD ops) /\
  peak_copy_action (emit_op CALLDATALOAD ops) /\
  peak_copy_action (emit_op ILOAD ops) /\ peak_copy_action (emit_op DLOAD ops) /\
  peak_copy_action (emit_void SSTORE ops) /\ peak_copy_action (emit_void TSTORE ops) /\
  peak_copy_action (emit_void ISTORE ops)
Proof
  simp[peak_copy_nonterminal_actions, is_terminator_def]
QED

Theorem peak_copy_ptr_actions[local,simp]:
  peak_copy_action (compile_ptr_load ctor imm loc addr) /\
  peak_copy_action (compile_ptr_store ctor imm loc addr v)
Proof
  Cases_on `loc` >> simp[compile_ptr_load_def, compile_ptr_store_def] >>
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_imm_load_word_def, compile_imm_store_word_def, peak_copy_action_bind]
QED

Triviality peak_copy_assignment_ptr_load:
  (!v. addr = Var v \/ imm = SOME (Var v) ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input
    (\x v. input v \/ x = Var v) (compile_ptr_load ctor imm loc addr)
Proof
  strip_tac >> Cases_on `ctor` >> Cases_on `imm` >> Cases_on `loc` >>
  simp[compile_ptr_load_def, compile_imm_load_word_def] >>
  TRY (irule peak_copy_assignment_action_op >> simp[]) >>
  TRY (irule peak_copy_assignment_op_bind >> simp[] >>
       rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac >>
       irule (BETA_RULE (Q.INST
         [`input` |-> `\v. input v \/ x = Var v`,
          `output` |-> `input : string -> bool`] peak_copy_assignment_op_output)) >>
       simp[]) >>
  metis_tac[]
QED

Triviality peak_copy_assignment_ptr_load_bind:
  (!v. addr = Var v \/ imm = SOME (Var v) ==> input v) /\
  (!x. peak_copy_assignment_action allowed pending opened
    (\v. input v \/ x = Var v) output (next x)) ==>
  peak_copy_assignment_action allowed pending opened input output
    (comp_bind (compile_ptr_load ctor imm loc addr) next)
Proof
  strip_tac >> irule peak_copy_assignment_keep_bind >>
  qexists_tac `\x v. input v \/ x = Var v` >>
  simp[] >> irule peak_copy_assignment_ptr_load >> metis_tac[]
QED

Triviality peak_copy_assignment_ptr_store:
  (!v. addr = Var v \/ value = Var v \/ imm = SOME (Var v) ==> input v) /\
  (!v. output v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input (\_. output)
    (compile_ptr_store ctor imm loc addr value)
Proof
  strip_tac >> Cases_on `ctor` >> Cases_on `imm` >> Cases_on `loc` >>
  simp[compile_ptr_store_def, compile_imm_store_word_def] >>
  TRY (irule peak_copy_assignment_op_bind >> simp[] >>
       rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac) >>
  irule peak_copy_assignment_void_output >> simp[] >> metis_tac[]
QED

Definition peak_word_copy_body_def[local]:
  peak_word_copy_body src dst load_loc store_loc ctor imm c =
    do src_off <- (if word_scale load_loc = 1 then emit_op ADD [src; Var c]
                   else do scaled <- emit_op MUL [Var c; Lit (n2w (word_scale load_loc))];
                           emit_op ADD [src; scaled] od);
       value <- compile_ptr_load ctor imm load_loc src_off;
       dst_off <- (if word_scale store_loc = 1 then emit_op ADD [dst; Var c]
                   else do scaled <- emit_op MUL [Var c; Lit (n2w (word_scale store_loc))];
                           emit_op ADD [dst; scaled] od);
       compile_ptr_store ctor imm store_loc dst_off value
    od
End

Theorem peak_word_copy_body_action[local,simp]:
  peak_copy_action (peak_word_copy_body src dst load_loc store_loc ctor imm c)
Proof
  simp[peak_word_copy_body_def] >>
  Cases_on `word_scale load_loc = 1` >> Cases_on `word_scale store_loc = 1` >>
  simp[peak_copy_action_bind]
QED

Theorem peak_word_copy_expand[local]:
  compile_word_copy_loop_base src dst nwords load_loc store_loc ctor imm =
  (do co <- fresh_label "wcopy_cond";
      bo <- fresh_label "wcopy_body";
      ex <- fresh_label "wcopy_exit";
      c <- fresh_var;
      emit_inst ASSIGN [Lit 0w] [c];
      emit_inst JMP [Label co] [];
      new_block co;
      done <- emit_op EQ [Var c; nwords];
      emit_inst JNZ [done; Label ex; Label bo] [];
      new_block bo;
      peak_word_copy_body src dst load_loc store_loc ctor imm c;
      next <- emit_op ADD [Var c; Lit 1w];
      emit_inst ASSIGN [next] [c];
      emit_inst JMP [Label co] [];
      new_block ex
   od)
Proof
  simp[compile_word_copy_loop_base_def, peak_word_copy_body_def,
       comp_ignore_bind_def, comp_bind_assoc]
QED

Theorem peak_word_copy_action[local,simp]:
  peak_copy_action (compile_word_copy_loop_base src dst nwords load_loc store_loc ctor imm)
Proof
  rewrite_tac[peak_word_copy_expand] >>
  ho_match_mp_tac peak_copy_scoped_loop_action >>
  simp[peak_copy_emit_op_var, peak_copy_stage_new_block]
QED

Triviality peak_word_copy_assignment:
  (!v. src = Var v \/ dst = Var v \/ nwords = Var v \/
       imm = SOME (Var v) ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input (\_. input)
    (compile_word_copy_loop_base src dst nwords load_loc store_loc ctor imm)
Proof
  strip_tac >> rewrite_tac[peak_word_copy_expand] >>
  ho_match_mp_tac peak_copy_assignment_loop >> rpt conj_tac
  >- (rpt gen_tac >>
      irule (BETA_RULE (Q.INST [`input` |-> `\v. input v \/ v = c`]
               peak_copy_assignment_action_op)) >>
      simp[] >> metis_tac[])
  >- (rpt gen_tac >> simp[peak_word_copy_body_def] >>
      Cases_on `word_scale load_loc = 1` >> Cases_on `word_scale store_loc = 1` >>
      simp[comp_bind_assoc] >>
      rpt (FIRST [irule peak_copy_assignment_op_bind,
                  irule peak_copy_assignment_ptr_load_bind] >>
           simp[] >> rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac) >>
      irule peak_copy_assignment_ptr_store >> simp[] >> metis_tac[]) >>
  metis_tac[peak_copy_assignment_close_block]
QED

Theorem peak_extend_word_copy_step:
  compile_state_ok st /\
  compile_word_copy_loop_base src dst nwords load_loc store_loc ctor imm st = (x,st') ==>
  peak_copy_step st st'
Proof
  strip_tac >>
  `peak_copy_action (compile_word_copy_loop_base src dst nwords
                       load_loc store_loc ctor imm)` by simp[] >>
  qpat_x_assum `peak_copy_action _` mp_tac >>
  pure_rewrite_tac[peak_copy_action_def] >> metis_tac[pairTheory.SND]
QED

Theorem peak_copy_slot_basic_actions[local,simp]:
  peak_copy_action (compile_memory_to_storage src dst n) /\
  peak_copy_action (compile_memory_to_transient src dst n) /\
  peak_copy_action (compile_word_copy_loop_op src dst nwords load_loc store_loc ctor) /\
  peak_copy_action (compile_lit_byte_offset src off) /\
  peak_copy_action (compile_bytestring_word_count src)
Proof
  simp[compile_memory_to_storage_def, compile_memory_to_transient_def,
       compile_word_copy_loop_def, compile_word_copy_loop_op_def,
       compile_bytestring_word_count_def, peak_copy_action_bind] >>
  Cases_on `off = 0` >> Cases_on `src` >> simp[compile_lit_byte_offset_def]
QED

Definition peak_slot_element_body_def[local]:
  peak_slot_element_body cenv src slot elem transient c =
    let size = type_memory_bytes cenv elem in
    do src_off <- emit_op MUL [Var c; Lit (n2w size)];
       src_elem <- emit_op ADD [src; src_off];
       slot_off <- emit_op MUL [Var c; Lit (n2w (size DIV 32))];
       slot_elem <- emit_op ADD [slot; slot_off];
       compile_store_slots cenv src_elem slot_elem elem transient
    od
End

Theorem peak_copy_elements_expand[local]:
  compile_copy_elements_to_slots cenv src slot elem nwords transient =
  (do loop <- begin_slot_loop "dyn" nwords;
      peak_slot_element_body cenv src slot elem transient (FST loop);
      end_slot_loop loop
   od)
Proof
  simp[Once compile_store_slots_def, peak_slot_element_body_def,
       comp_ignore_bind_def, comp_bind_assoc]
QED

Theorem peak_store_slots_copy_family[local]:
  (!cenv src slot ty transient.
     peak_copy_action (compile_store_slots cenv src slot ty transient)) /\
  (!cenv src slot members mem_off slot_off transient.
     peak_copy_action (compile_store_slots_members cenv src slot members
                         mem_off slot_off transient)) /\
  (!cenv src slot elem nwords transient.
     peak_copy_action (compile_copy_elements_to_slots cenv src slot elem nwords transient))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> simp[Once compile_store_slots_def] >>
      Cases_on `transient` >> gvs[] >>
      rpt IF_CASES_TAC >> gvs[peak_copy_action_bind, peak_copy_action_ignore_bind] >>
      Cases_on `ty` >> gvs[] >> Cases_on `b` >>
      gvs[peak_copy_action_bind, peak_copy_action_ignore_bind])
  >- simp[Once compile_store_slots_def]
  >- (rpt gen_tac >> strip_tac >> simp[Once compile_store_slots_def] >>
      rpt (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
           simp[] >> rpt gen_tac) >> simp[])
  >> rpt gen_tac >> strip_tac >> rewrite_tac[peak_copy_elements_expand] >>
  irule peak_slot_loop_copy_action >> gen_tac >> simp[peak_slot_element_body_def] >>
  rpt (irule peak_copy_action_bind >> simp[] >> rpt gen_tac)
QED

Triviality peak_copy_assignment_lit_offset_bind:
  (!v. addr = Var v ==> input v) /\
  (!x. peak_copy_assignment_action allowed pending opened
    (\v. input v \/ x = Var v) output (next x)) ==>
  peak_copy_assignment_action allowed pending opened input output
    (comp_bind (compile_lit_byte_offset addr off) next)
Proof
  strip_tac >> irule peak_copy_assignment_keep_bind >>
  qexists_tac `\x v. input v \/ x = Var v` >> simp[] >>
  Cases_on `addr` >> Cases_on `off = 0` >>
  fs[compile_lit_byte_offset_def, peak_copy_assignment_let_operand] >>
  TRY (irule peak_copy_assignment_action_op >> simp[]) >> metis_tac[]
QED

Theorem peak_store_slots_assignment_family[local]:
  (!ce src slot ty transient input allowed pending.
     (!v. src = Var v \/ slot = Var v ==> input v) ==>
     peak_copy_assignment_action allowed pending [] input (\_. input)
       (compile_store_slots ce src slot ty transient)) /\
  (!ce src slot members mem_off slot_off transient input allowed pending.
     (!v. src = Var v \/ slot = Var v ==> input v) ==>
     peak_copy_assignment_action allowed pending [] input (\_. input)
       (compile_store_slots_members ce src slot members mem_off slot_off transient)) /\
  (!ce src slot elem nwords transient input allowed pending.
     (!v. src = Var v \/ slot = Var v \/ nwords = Var v ==> input v) ==>
     peak_copy_assignment_action allowed pending [] input (\_. input)
       (compile_copy_elements_to_slots ce src slot elem nwords transient))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[Once compile_store_slots_def]
  >- suspend "members"
  >> suspend "elements"
QED

Resume peak_store_slots_assignment_family[dispatch]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_slots_def] >>
  rpt gen_tac >> strip_tac >>
  IF_CASES_TAC
  >- (IF_CASES_TAC
      >- (irule peak_copy_assignment_op_bind >> simp[] >>
          rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac >>
          Cases_on `transient` >> gvs[] >>
          irule peak_copy_assignment_void_output >> simp[] >> metis_tac[]) >>
      Cases_on `transient` >>
      simp[compile_memory_to_storage_def, compile_memory_to_transient_def,
           compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
      irule peak_copy_assignment_keep_ignore >> simp[] >>
      irule peak_word_copy_assignment >> simp[] >> metis_tac[]) >>
  IF_CASES_TAC
  >- (simp[compile_bytestring_word_count_def, comp_bind_assoc] >>
      ntac 3 (irule peak_copy_assignment_op_bind >> simp[] >>
              rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac) >>
      simp[compile_word_copy_loop_op_def] >>
      irule peak_copy_assignment_forget >> simp[] >>
      irule peak_copy_assignment_keep_ignore >> simp[] >>
      irule peak_word_copy_assignment >> simp[] >> metis_tac[]) >>
  IF_CASES_TAC >- simp[peak_copy_assignment_emit_void] >>
  Cases_on `ty` >> gvs[peak_copy_assignment_emit_void]
  >- metis_tac[]
  >- (Cases_on `b` >> gvs[]
      >- metis_tac[] >>
      ntac 3 (irule peak_copy_assignment_op_bind >> simp[] >>
              rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac) >>
      irule peak_copy_assignment_keep_ignore >> conj_tac
      >- (first_x_assum irule >> metis_tac[]) >>
      Cases_on `transient` >> gvs[] >>
      irule peak_copy_assignment_void_output >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Resume peak_store_slots_assignment_family[members]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_slots_def] >>
  rpt gen_tac >> strip_tac >>
  ntac 2 (irule peak_copy_assignment_lit_offset_bind >> simp[] >>
          rpt (conj_tac >- metis_tac[]) >> gen_tac) >>
  irule peak_copy_assignment_keep_ignore >> conj_tac
  >- (first_x_assum irule >> metis_tac[]) >>
  irule peak_copy_assignment_forget >> simp[] >>
  first_x_assum irule >> metis_tac[]
QED

Resume peak_store_slots_assignment_family[elements]:
  rpt gen_tac >> strip_tac >> rewrite_tac[peak_copy_elements_expand] >>
  rpt gen_tac >> strip_tac >>
  irule peak_slot_loop_copy_assignment >> simp[] >>
  rpt (conj_tac >- metis_tac[]) >>
  rpt gen_tac >> simp[peak_slot_element_body_def] >>
  ntac 4 (irule peak_copy_assignment_op_bind >> simp[] >>
          rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac) >>
  irule peak_copy_assignment_forget >> simp[] >>
  first_x_assum irule >> metis_tac[]
QED

Finalise peak_store_slots_assignment_family[local]

Theorem peak_store_slots_copy_step:
  compile_state_ok st ==>
  peak_copy_step st (SND (compile_store_slots cenv src slot ty transient st))
Proof
  simp[GSYM peak_copy_action_def, peak_store_slots_copy_family] >>
  metis_tac[peak_copy_action_def, peak_store_slots_copy_family]
QED

Theorem peak_extend_prefix_emit[local,simp]:
  peak_copy_action (emit_op ALLOCA ops) /\
  peak_copy_action (emit_void CALLDATACOPY ops)
Proof
  simp[peak_copy_nonterminal_actions, is_terminator_def]
QED

Theorem peak_extend_prefix_ops[local,simp]:
  peak_copy_action (compile_alloc_buffer bytes) /\
  peak_copy_action (compile_imm_load_word ctor imm src) /\
  peak_copy_action (compile_storage_to_memory src dst words) /\
  peak_copy_action (compile_transient_to_memory src dst words)
Proof
  simp[compile_alloc_buffer_def, compile_storage_to_memory_def,
       compile_transient_to_memory_def, compile_word_copy_loop_def,
       compile_word_copy_loop_op_def, peak_copy_action_bind] >>
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_imm_load_word_def, peak_copy_action_bind]
QED

Theorem peak_imm_copy_to_memory_action[local,simp]:
  !n src dst off. peak_copy_action (compile_imm_copy_to_memory ctor imm src dst n off)
Proof
  Induct >> simp[compile_imm_copy_to_memory_def, peak_copy_action_bind,
                 peak_copy_action_ignore_bind]
QED

Theorem peak_ensure_in_memory_action[local,simp]:
  peak_copy_action (compile_ensure_in_memory ptr_op loc bytes words ctor imm)
Proof
  Cases_on `loc` >> Cases_on `words = 1` >>
  simp[compile_ensure_in_memory_def, peak_copy_action_bind,
       peak_copy_action_ignore_bind] >>
  rpt (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
       simp[] >> rpt gen_tac)
QED

Theorem peak_unwrap_copy_action[local,simp]:
  peak_copy_action (unwrap_value ce vv)
Proof
  Cases_on `vv` >> simp[exprLoweringTheory.unwrap_value_def] >> IF_CASES_TAC >> simp[] >>
  Cases_on `p.ptr_location` >> simp[]
QED

Definition peak_extend_size_def[local]:
  peak_extend_size ce elem src =
    do len <- emit_op MLOAD [src];
       size <- emit_op MUL [len; Lit (n2w (type_memory_bytes ce elem))];
       emit_op ADD [Lit 32w; size]
    od
End

Definition peak_extend_stage_body_def[local]:
  peak_extend_stage_body ce sty elem src_data dst_data c =
    do src_off <- emit_op MUL [Var c; Lit (n2w (type_memory_bytes ce sty))];
       dst_off <- emit_op MUL [Var c; Lit (n2w (type_memory_bytes ce elem))];
       src_elem <- emit_op ADD [src_data; src_off];
       dst_elem <- emit_op ADD [dst_data; dst_off];
       compile_store_memory_typed ce dst_elem elem src_elem sty
    od
End

Definition peak_extend_stage_copy_def[local]:
  peak_extend_stage_copy ce src sty elem total scratch =
    if sty = elem then compile_copy_memory_dynamic scratch src total
    else
      do len <- emit_op MLOAD [src];
         emit_void MSTORE [scratch; len];
         src_data <- emit_op ADD [src; Lit 32w];
         dst_data <- emit_op ADD [scratch; Lit 32w];
         loop <- begin_slot_loop "typed_elem_copy" len;
         peak_extend_stage_body ce sty elem src_data dst_data (FST loop);
         end_slot_loop loop
      od
End

Theorem peak_extend_stage_copy_action[local,simp]:
  peak_copy_action (peak_extend_stage_copy ce src sty elem total_op scratch)
Proof
  simp[peak_extend_stage_copy_def] >> IF_CASES_TAC >> simp[] >>
  ntac 4 (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
          simp[] >> rpt gen_tac) >>
  irule peak_slot_loop_copy_action >> gen_tac >>
  simp[peak_extend_stage_body_def, peak_copy_action_bind, peak_typed_copy_family]
QED

Definition peak_extend_finish_copy_def[local]:
  peak_extend_finish_copy ce dst loc elem cap staged =
    let ctor = ce.ce_is_ctor in
    let imm = ce.ce_imm_alloca in
    let elem_size = elem_size_in_location ce loc elem in
    do dst_len <- compile_ptr_load ctor imm loc dst;
       src_len <- emit_op MLOAD [staged];
       total <- emit_op ADD [dst_len; src_len];
       fits <- emit_op LT [total; Lit (n2w (SUC cap))];
       emit_void ASSERT [fits];
       src_data <- emit_op ADD [staged; Lit 32w];
       dst_data <- emit_op ADD [dst; Lit (n2w (word_scale loc))];
       off <- emit_op MUL [dst_len; Lit (n2w elem_size)];
       dst_start <- emit_op ADD [dst_data; off];
       (case loc of
          LocStorage => compile_copy_elements_to_slots ce src_data dst_start elem src_len F
        | LocTransient => compile_copy_elements_to_slots ce src_data dst_start elem src_len T
        | LocMemory => do bytes <- emit_op MUL [src_len; Lit (n2w elem_size)];
                          compile_copy_memory_dynamic dst_start src_data bytes od
        | LocCode => do
            words <- emit_op MUL [src_len; Lit (n2w (elem_size DIV 32))];
            compile_word_copy_loop_base src_data dst_start words LocMemory LocCode ctor imm;
            return () od
        | LocCalldata => emit_void INVALID []);
       compile_ptr_store ctor imm loc dst total
    od
End

Theorem peak_extend_finish_copy_action[local,simp]:
  peak_copy_action (peak_extend_finish_copy ce dst loc elem cap staged)
Proof
  Cases_on `loc` >>
  simp[peak_extend_finish_copy_def] >>
  rpt (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
       simp[peak_store_slots_copy_family] >> rpt gen_tac)
QED

Triviality peak_extend_stage_copy_assignment:
  (!v. src = Var v \/ total_op = Var v \/ scratch = Var v ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input (\_. input)
    (peak_extend_stage_copy ce src sty elem total_op scratch)
Proof
  strip_tac >> simp[peak_extend_stage_copy_def] >> IF_CASES_TAC >> simp[]
  >- (irule peak_copy_assignment_copy_memory_dynamic >> metis_tac[]) >>
  irule peak_copy_assignment_op_bind >> simp[] >>
  rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac >>
  irule peak_copy_assignment_void_ignore >> simp[] >>
  rpt (conj_tac >- (rpt strip_tac >> gvs[])) >>
  ntac 2 (irule peak_copy_assignment_op_bind >> simp[] >>
          rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac) >>
  irule peak_copy_assignment_forget >> simp[] >>
  irule peak_slot_loop_copy_assignment >> simp[] >>
  rpt gen_tac >> simp[peak_extend_stage_body_def] >>
  ntac 4 (irule peak_copy_assignment_op_bind >> simp[] >>
          rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac) >>
  irule peak_copy_assignment_forget >> simp[] >>
  irule (CONJUNCT1 peak_typed_copy_assignment_family) >> metis_tac[]
QED

Triviality peak_extend_finish_copy_assignment:
  (!v. dst = Var v \/ staged = Var v \/ ce.ce_imm_alloca = SOME (Var v) ==>
       input v) ==>
  peak_copy_assignment_action allowed pending [] input (\_. input)
    (peak_extend_finish_copy ce dst loc elem cap staged)
Proof
  strip_tac >> simp[peak_extend_finish_copy_def] >>
  irule peak_copy_assignment_ptr_load_bind >> simp[] >>
  rpt (conj_tac >- metis_tac[]) >> gen_tac >>
  rpt (FIRST [irule peak_copy_assignment_op_bind,
              irule peak_copy_assignment_void_ignore] >>
       simp[] >> rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> rpt gen_tac) >>
  irule peak_copy_assignment_keep_ignore >> conj_tac
  >- (Cases_on `loc` >> simp[peak_copy_assignment_emit_void]
      >- (irule peak_copy_assignment_op_bind >> simp[] >>
          rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac >>
          irule peak_copy_assignment_copy_memory_dynamic >> simp[] >> metis_tac[])
      >- (irule (CONJUNCT2 (CONJUNCT2 peak_store_slots_assignment_family)) >>
          metis_tac[])
      >- (irule (CONJUNCT2 (CONJUNCT2 peak_store_slots_assignment_family)) >>
          metis_tac[])
      >>
      irule peak_copy_assignment_op_bind >> simp[] >>
      rpt (conj_tac >- (rpt strip_tac >> gvs[])) >> gen_tac >>
      irule peak_copy_assignment_forget >> simp[] >>
      irule peak_copy_assignment_keep_ignore >> simp[] >>
      irule peak_word_copy_assignment >> simp[] >> metis_tac[]) >>
  irule peak_copy_assignment_ptr_store >> simp[] >> metis_tac[]
QED

val split_extend_copy_emits =
  rpt (FIRST [irule extend_copy_emits_bind, irule extend_copy_emits_ignore, conj_tac] >>
       simp[] >> rpt gen_tac);

Theorem peak_extend_stage_copy_emits[local,simp]:
  extend_copy_emits (peak_extend_stage_copy ce src sty elem total_op scratch)
Proof
  simp[peak_extend_stage_copy_def] >> IF_CASES_TAC >> simp[] >>
  split_extend_copy_emits >>
  simp[peak_extend_stage_body_def] >> split_extend_copy_emits >>
  simp[extend_typed_copy_emits]
QED

Theorem peak_extend_finish_copy_emits[local,simp]:
  extend_copy_emits (peak_extend_finish_copy ce dst loc elem cap staged)
Proof
  simp[peak_extend_finish_copy_def] >>
  ho_match_mp_tac extend_copy_emits_after_load_lengths >> rpt gen_tac >>
  split_extend_copy_emits >> Cases_on `loc` >> simp[] >>
  split_extend_copy_emits >> simp[extend_slot_copy_emits]
QED

val split_extend_copy_outputs =
  rpt (FIRST [irule extend_copy_outputs_bind, irule extend_copy_outputs_ignore, conj_tac] >>
       simp[] >> rpt gen_tac);

Theorem peak_extend_stage_copy_outputs[local,simp]:
  extend_copy_outputs reserved (peak_extend_stage_copy ce src sty elem total_op scratch)
Proof
  simp[peak_extend_stage_copy_def, compile_copy_memory_dynamic_def] >>
  IF_CASES_TAC >> simp[] >>
  ntac 4 (FIRST [irule extend_copy_outputs_bind, irule extend_copy_outputs_ignore] >>
          simp[] >> rpt gen_tac) >>
  ho_match_mp_tac extend_copy_outputs_slot_loop >> gen_tac >>
  simp[peak_extend_stage_body_def] >> split_extend_copy_outputs >>
  simp[extend_typed_copy_outputs]
QED

Theorem peak_extend_finish_copy_outputs[local,simp]:
  extend_copy_outputs reserved (peak_extend_finish_copy ce dst loc elem cap staged)
Proof
  simp[peak_extend_finish_copy_def] >>
  split_extend_copy_outputs >> Cases_on `loc` >> simp[] >>
  split_extend_copy_outputs >> simp[extend_slot_copy_outputs, compile_copy_memory_dynamic_def]
QED

Theorem peak_extend_array_split[local]:
  compile_extend_array ce dst loc elem cap sty vv =
    do sz_src <- (do src <- unwrap_value ce vv;
                     size <- peak_extend_size ce elem src;
                     return (size,src) od);
       scratch <- compile_alloc_dynamic (FST sz_src);
       (do peak_extend_stage_copy ce (SND sz_src) sty elem (FST sz_src) scratch;
           peak_extend_finish_copy ce dst loc elem cap scratch od);
       emit_void SETFMP [scratch]
    od
Proof
  simp[compile_extend_array_def, stage_extend_source_def, peak_extend_size_def,
       peak_extend_stage_copy_def, peak_extend_stage_body_def, peak_extend_finish_copy_def,
       comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return]
QED

Theorem peak_extend_prefix_action[local,simp]:
  peak_copy_action (do src <- unwrap_value ce vv;
                      size <- peak_extend_size ce elem src;
                      return (size,src) od)
Proof
  simp[peak_extend_size_def, peak_copy_action_bind]
QED

Definition peak_single_append_def[local]:
  peak_single_append a b i <=>
    b.cs_blocks = a.cs_blocks /\ b.cs_current_bb = a.cs_current_bb /\
    b.cs_current_insts = a.cs_current_insts ++ [i]
End

Triviality peak_single_append_added:
  peak_single_append a b i ==> added_insts a b = [i]
Proof
  simp[peak_single_append_def, added_insts_def, state_insts_def, all_blocks_def] >>
  strip_tac >> asm_rewrite_tac[] >> simp[DROP_APPEND, DROP_LENGTH_TOO_LONG]
QED

Theorem peak_alloc_append[local]:
  compile_state_ok a /\ compile_alloc_dynamic sz a = (scratch,b) ==>
  peak_emit_step {} a b /\
  scratch = Var (STRING #"%" (toString a.cs_next_var)) /\
  a.cs_next_var < b.cs_next_var /\
  peak_single_append a b
    (mk_inst a.cs_next_id DALLOCA [sz] [STRING #"%" (toString a.cs_next_var)])
Proof
  strip_tac >> conj_tac
  >- (`peak_emit_step {} a (SND (emit_op DALLOCA [sz] a))` by
        simp[peak_emit_step_emit_helpers, get_successors_def, mk_inst_def, is_terminator_def] >>
      fs[compile_alloc_dynamic_def] >> metis_tac[pairTheory.SND]) >>
  gvs[compile_alloc_dynamic_def, emit_op_def, comp_bind_def, comp_ignore_bind_def,
      comp_return_def, fresh_id_def, fresh_var_def, emit_def, peak_single_append_def]
QED

Theorem peak_restore_append[local]:
  compile_state_ok b /\ emit_void SETFMP [scratch] b = (x,c) ==>
  peak_emit_step {} b c /\
  peak_single_append b c (mk_inst b.cs_next_id SETFMP [scratch] [])
Proof
  strip_tac >> conj_tac
  >- (`peak_emit_step {} b (SND (emit_void SETFMP [scratch] b))` by
        simp[peak_emit_step_emit_helpers, get_successors_def, mk_inst_def, is_terminator_def] >>
      metis_tac[pairTheory.SND]) >>
  gvs[emit_void_def, comp_bind_def, fresh_id_def, emit_def, peak_single_append_def]
QED

Theorem peak_single_append_position[local]:
  peak_single_append a b i /\ peak_new_position a b bb j ==>
  bb.bb_label = a.cs_current_bb /\ j = LENGTH a.cs_current_insts /\
  EL j bb.bb_instructions = i
Proof
  simp[peak_single_append_def, peak_new_position_def, all_blocks_def] >>
  strip_tac >> gvs[EL_APPEND_EQN] >>
  `j = LENGTH a.cs_current_insts` by decide_tac >> simp[]
QED

Theorem peak_copy_no_critical_position[local]:
  peak_copy_step a b /\ peak_new_position a b bb j ==>
  (EL j bb.bb_instructions).inst_opcode <> DALLOCA /\
  (EL j bb.bb_instructions).inst_opcode <> SETFMP
Proof
  strip_tac >>
  `MEM (EL j bb.bb_instructions) (added_insts a b)` by
    (irule peak_new_position_added >> fs[peak_copy_step_def, peak_emit_step_def]) >>
  fs[peak_copy_step_def, EVERY_MEM] >> metis_tac[]
QED

Theorem peak_scratch_positions[local]:
  peak_emit_step {} a a1 /\ peak_copy_step a1 b /\ peak_emit_step {} b c /\
  peak_single_append a a1 ai /\ ai.inst_opcode = DALLOCA /\
  peak_single_append b c ri /\ ri.inst_opcode = SETFMP /\
  peak_new_position a c bb j ==>
  ((EL j bb.bb_instructions).inst_opcode = DALLOCA ==>
    bb.bb_label = a.cs_current_bb /\ j = LENGTH a.cs_current_insts) /\
  ((EL j bb.bb_instructions).inst_opcode = SETFMP ==>
    bb.bb_label = b.cs_current_bb /\ j = LENGTH b.cs_current_insts)
Proof
  strip_tac >>
  `cs_extends a a1 /\ cs_extends a1 b /\ cs_extends b c /\
   cs_extends a b /\ compile_state_ok b /\ compile_state_ok c` by
    (fs[peak_copy_step_def, peak_emit_step_def] >> metis_tac[cs_extends_trans]) >>
  Cases_on `peak_new_position b c bb j`
  >- (drule_all peak_single_append_position >> simp[]) >>
  drule_all peak_new_position_split >> strip_tac >>
  Cases_on `peak_new_position a1 b old j`
  >- (drule_all peak_copy_no_critical_position >> simp[]) >>
  `?old' ext'. peak_new_position a a1 old' j /\ old.bb_label = old'.bb_label /\
    old.bb_instructions = old'.bb_instructions ++ ext' /\
    EL j old.bb_instructions = EL j old'.bb_instructions` by
    (irule peak_new_position_split >> simp[] >> qexists_tac `b` >> simp[]) >>
  drule_all peak_single_append_position >> simp[]
QED

Theorem peak_copy_preserves_scratch[local]:
  peak_copy_step a1 b /\ n < a1.cs_next_var ==>
  EVERY (\i. ~MEM (STRING #"%" (toString n)) i.inst_outputs /\
      ~MEM i.inst_opcode
        [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
         INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI])
    (added_insts a1 b)
Proof
  strip_tac >> simp[EVERY_MEM] >> gen_tac >> disch_tac >>
  fs[peak_copy_step_def, EVERY_MEM] >>
  qpat_x_assum `!i. MEM i (added_insts a1 b) ==> _` drule >>
  strip_tac >> simp[] >> strip_tac >>
  first_x_assum drule >> simp[ASCIInumbersTheory.toString_inj] >> decide_tac
QED

(* Read back the old current block, the completed middle blocks, and the
   still-open restore prefix from an append transition. *)
Theorem peak_copy_block_frame[local]:
  cs_extends a b /\ compile_state_ok b ==>
  if b.cs_current_bb = a.cs_current_bb then
    b.cs_blocks = a.cs_blocks /\ b.cs_current_insts = a.cs_current_insts ++ added_insts a b
  else
    ?tail mids.
      b.cs_blocks = REVERSE mids ++
        <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts ++ tail|>
        :: a.cs_blocks /\
      added_insts a b = tail ++ FLAT (MAP (\bb. bb.bb_instructions) mids) ++ b.cs_current_insts /\
      added_labels a b = MAP (\bb. bb.bb_label) mids ++ [b.cs_current_bb]
Proof
  strip_tac >> qpat_assum `cs_extends a b` (strip_assume_tac o REWRITE_RULE [cs_extends_def]) >>
  Cases_on `new = []` >> gvs[IS_PREFIX_APPEND]
  >- (`state_insts b = state_insts a ++ l` by
        simp[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
      simp[added_insts_def, DROP_LENGTH_APPEND]) >>
  `b.cs_current_bb <> a.cs_current_bb` by
    (strip_tac >> fs[compile_state_ok_def, MEM_MAP] >>
     metis_tac[MEM_LAST_NOT_NIL, MEM_APPEND]) >>
  `LAST new = <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts ++ l|>` by
    simp[basic_block_component_equality] >>
  `new = FRONT new ++ [LAST new]` by simp[APPEND_FRONT_LAST] >>
  `all_blocks b = REVERSE a.cs_blocks ++ [LAST new] ++ REVERSE (FRONT new) ++
    [<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>]` by
    (pure_rewrite_tac[all_blocks_def] >>
     qpat_assum `b.cs_blocks = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `new = _ ++ _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     simp[REVERSE_APPEND, APPEND_ASSOC]) >>
  simp[] >> qexistsl_tac [`l`, `REVERSE (FRONT new)`] >> simp[] >>
  conj_tac >- metis_tac[] >>
  conj_tac
  >- (`state_insts b = state_insts a ++
          (l ++ FLAT (MAP (\bb. bb.bb_instructions) (REVERSE (FRONT new))) ++
             b.cs_current_insts)` by
        (rewrite_tac[state_insts_def] >>
         qpat_assum `all_blocks b = _` (PURE_ONCE_REWRITE_TAC o single) >>
         simp[all_blocks_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC]) >>
      drule state_insts_cs_extends >>
      qpat_assum `state_insts b = _` (PURE_ONCE_REWRITE_TAC o single) >>
      pure_rewrite_tac[APPEND_11] >> simp[]) >>
  irule peak_added_labels_from_stream >>
  qpat_assum `all_blocks b = _` (PURE_ONCE_REWRITE_TAC o single) >>
  simp[all_blocks_def, MAP_APPEND, APPEND_ASSOC]
QED

Theorem peak_interval_markers[local]:
  EL (LENGTH pre) (pre ++ [i] ++ mid) = i /\
  DROP (SUC (LENGTH pre)) (pre ++ [i] ++ mid) = mid /\
  TAKE (LENGTH pre) (pre ++ [i] ++ mid) = pre
Proof
  simp[EL_APPEND_EQN, DROP_APPEND, TAKE_APPEND1, DROP_LENGTH_TOO_LONG,
       ADD1]
QED

Theorem peak_extend_same_witness[local]:
  MEM bb bbs /\ bb.bb_instructions = pre ++ [ai] ++ between ++ [ri] /\
  r = LENGTH (pre ++ [ai] ++ between) /\
  ai.inst_opcode = DALLOCA /\ ai.inst_outputs = [v] /\
  ri.inst_opcode = SETFMP /\ ri.inst_operands = [Var v] /\
  EVERY (\i. ~MEM v i.inst_outputs /\ ~MEM i.inst_opcode
    [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
     INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI]) between /\
  EVERY (\i. ~MEM i.inst_opcode [JMP; JNZ; DJMP]) between ==>
  extend_restore_ok bbs bb (LENGTH pre) [] bb r
Proof
  strip_tac >> qpat_x_assum `r = _` SUBST_ALL_TAC >>
  `EL (LENGTH (pre ++ [ai] ++ between)) bb.bb_instructions = ri` by
    simp[EL_APPEND_EQN] >>
  `LENGTH (pre ++ [ai] ++ between) - SUC (LENGTH pre) = LENGTH between` by
    (simp[] >> decide_tac) >>
  fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM,
     EL_APPEND_EQN, DROP_APPEND, DROP_LENGTH_TOO_LONG, ADD1, TAKE_LENGTH_APPEND]
QED

Theorem peak_extend_cross_witness[local]:
  bbs = old ++ [b0] ++ mids ++ [bk] /\
  b0.bb_instructions = pre ++ [ai] ++ tail /\
  bk.bb_instructions = post ++ [ri] /\
  ai.inst_opcode = DALLOCA /\ ai.inst_outputs = [v] /\
  ri.inst_opcode = SETFMP /\ ri.inst_operands = [Var v] /\
  targets = bk.bb_label INSERT set (MAP (\bb. bb.bb_label) mids) /\
  b0.bb_label NOTIN targets /\ ~MEM (HD bbs) (bk::mids) /\
  EVERY (\i. ~MEM v i.inst_outputs /\ ~MEM i.inst_opcode
    [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
     INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI])
    (tail ++ FLAT (MAP (\bb. bb.bb_instructions) mids) ++ post) /\
  EVERY (\i. ~MEM i.inst_opcode [JMP; JNZ; DJMP]) post /\
  EVERY (\i. EVERY (\lbl. lbl IN targets) (extend_window_targets i))
    (tail ++ FLAT (MAP (\bb. bb.bb_instructions) mids)) /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN targets) (extend_window_targets i)) pre /\
  EVERY (\bb. EVERY (\i. EVERY (\lbl. lbl NOTIN targets) (extend_window_targets i))
    bb.bb_instructions) (old ++ [bk]) ==>
  extend_restore_ok bbs b0 (LENGTH pre) mids bk (LENGTH post)
Proof
  strip_tac >> qpat_x_assum `targets = _` SUBST_ALL_TAC >>
  `b0 <> bk` by (fs[] >> metis_tac[]) >>
  fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM,
     peak_interval_markers, TAKE_LENGTH_APPEND, EL_APPEND_EQN, peak_every_flat_map] >>
  conj_tac >- (fs[EVERY_MEM] >> simp[]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_scratch_same_layout[local]:
  peak_copy_step a1 b /\ n < a1.cs_next_var /\
  peak_single_append a a1 ai /\ peak_single_append b c ri /\
  b.cs_current_bb = a1.cs_current_bb /\
  ai.inst_opcode = DALLOCA /\ ai.inst_outputs = [STRING #"%" (toString n)] /\
  ri.inst_opcode = SETFMP /\ ri.inst_operands = [Var (STRING #"%" (toString n))] ==>
  ?bb. bb.bb_label = a.cs_current_bb /\ bb.bb_label = b.cs_current_bb /\
    peak_restore_region a c bb (LENGTH a.cs_current_insts) [] bb (LENGTH b.cs_current_insts) /\
    extend_copy_slices a1 b =
      [TAKE (LENGTH b.cs_current_insts - SUC (LENGTH a.cs_current_insts))
         (DROP (SUC (LENGTH a.cs_current_insts)) bb.bb_instructions)]
Proof
  strip_tac >>
  `cs_extends a1 b /\ compile_state_ok b` by fs[peak_copy_step_def, peak_emit_step_def] >>
  drule_all peak_copy_block_frame >> simp[] >> strip_tac >>
  drule_all peak_copy_preserves_scratch >> strip_tac >>
  `EVERY (\i. ~MEM i.inst_opcode [JMP; JNZ; DJMP]) (added_insts a1 b)` by
    fs[peak_copy_step_def, DROP_LENGTH_APPEND] >>
  qexists_tac `<| bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts |>` >>
  fs[peak_single_append_def, peak_restore_region_def] >>
  reverse conj_tac
  >- (`extend_copy_slices a1 b = [added_insts a1 b]` by
        (irule (SIMP_RULE list_ss []
          (Q.INST [`tail` |-> `[]`] extend_copy_slices_prefix)) >>
         simp[all_blocks_def]) >>
      fs[DROP_APPEND, DROP_LENGTH_TOO_LONG, TAKE_LENGTH_APPEND, ADD1,
         DECIDE ``n + 1 - (n + (1 + k)) = 0``]) >>
  irule peak_extend_same_witness >> simp[all_blocks_def] >>
  metis_tac[]
QED

Theorem peak_copy_targets_future[local]:
  peak_copy_step a1 b ==>
  set (added_labels a1 b) SUBSET compiler_labels_future a1.cs_next_label
Proof
  simp[peak_copy_step_def, peak_emit_step_def, SUBSET_DEF, EVERY_MEM] >> metis_tac[]
QED

Theorem peak_copy_avoids_old_targets[local]:
  set (added_labels a1 b) SUBSET compiler_labels_future a1.cs_next_label /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a1.cs_next_label)
    (extend_window_targets i)) (state_insts a1) ==>
  EVERY (\i. EVERY (\lbl. ~MEM lbl (added_labels a1 b)) (extend_window_targets i))
    a1.cs_current_insts /\
  EVERY (\bb. EVERY (\i. EVERY (\lbl. ~MEM lbl (added_labels a1 b))
    (extend_window_targets i)) bb.bb_instructions) (REVERSE a1.cs_blocks)
Proof
  simp[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, peak_every_flat_map] >>
  simp[EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_copy_avoids_entry[local]:
  compile_state_ok a1 /\
  set (added_labels a1 b) SUBSET compiler_labels_future a1.cs_next_label /\
  bbs = REVERSE a1.cs_blocks ++ [b0] ++ mids ++ [bk] /\
  b0.bb_label = a1.cs_current_bb /\
  added_labels a1 b = MAP (\bb. bb.bb_label) mids ++ [bk.bb_label] ==>
  b0.bb_label NOTIN set (added_labels a1 b) /\ ~MEM (HD bbs) (bk::mids)
Proof
  strip_tac >>
  `b0.bb_label NOTIN compiler_labels_future a1.cs_next_label` by
    fs[compile_state_ok_def, bound_labels_def, DISJOINT_ALT] >>
  `EVERY (\bb. bb.bb_label IN compiler_labels_future a1.cs_next_label) (bk::mids)` by
    (fs[SUBSET_DEF, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  conj_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >>
  `HD bbs = b0 \/ MEM (HD bbs) a1.cs_blocks` by
    (Cases_on `REVERSE a1.cs_blocks` >> fs[] >> metis_tac[MEM_REVERSE, MEM]) >>
  strip_tac >>
  `MEM (HD bbs) (all_blocks a1) \/ HD bbs = b0` by
    metis_tac[peak_finished_block_in_stream] >>
  fs[EVERY_MEM] >> metis_tac[peak_bound_block_not_future]
QED

Theorem peak_copy_internal_targets[local]:
  peak_copy_step a1 b ==>
  EVERY (\i. EVERY (\lbl. lbl IN set (added_labels a1 b)) (extend_window_targets i))
    (added_insts a1 b)
Proof
  simp[peak_copy_step_def, EVERY_MEM] >> metis_tac[peak_window_target_successor]
QED

Theorem peak_window_targets_branch_free[local]:
  ~MEM i.inst_opcode [JMP; JNZ; DJMP] ==> extend_window_targets i = []
Proof
  Cases_on `i.inst_opcode` >> simp[loweringCallBudgetHistoryTheory.extend_window_targets_def]
QED

Theorem peak_scratch_cross_layout[local]:
  compile_state_ok a1 /\ peak_copy_step a1 b /\ n < a1.cs_next_var /\
  peak_single_append a a1 ai /\ peak_single_append b c ri /\
  b.cs_current_bb <> a1.cs_current_bb /\
  ai.inst_opcode = DALLOCA /\ ai.inst_outputs = [STRING #"%" (toString n)] /\
  ri.inst_opcode = SETFMP /\ ri.inst_operands = [Var (STRING #"%" (toString n))] /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a1.cs_next_label)
    (extend_window_targets i)) (state_insts a1) /\
  a.cs_next_label <= a1.cs_next_label ==>
  ?b0 mids bk. b0.bb_label = a.cs_current_bb /\ bk.bb_label = b.cs_current_bb /\
    peak_restore_region a c b0 (LENGTH a.cs_current_insts) mids bk (LENGTH b.cs_current_insts) /\
    extend_copy_slices a1 b = DROP (SUC (LENGTH a.cs_current_insts)) b0.bb_instructions ::
      MAP (\bb. bb.bb_instructions) mids ++ [TAKE (LENGTH b.cs_current_insts) bk.bb_instructions]
Proof
  strip_tac >>
  `cs_extends a1 b /\ compile_state_ok b` by fs[peak_copy_step_def, peak_emit_step_def] >>
  drule_all peak_copy_block_frame >> simp[] >> strip_tac >>
  drule peak_copy_targets_future >> strip_tac >>
  drule_all peak_copy_avoids_old_targets >> strip_tac >>
  drule_all peak_copy_preserves_scratch >> strip_tac >>
  drule peak_copy_internal_targets >> strip_tac >>
  qabbrev_tac `b0 = <|bb_label := a1.cs_current_bb;
                      bb_instructions := a1.cs_current_insts ++ tail|>` >>
  qabbrev_tac `bk = <|bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts|>` >>
  `b0.bb_label = a1.cs_current_bb /\ bk.bb_label = b.cs_current_bb /\
   b0.bb_instructions = a.cs_current_insts ++ [ai] ++ tail /\
   bk.bb_instructions = b.cs_current_insts ++ [ri] /\ c.cs_blocks = b.cs_blocks /\
   a1.cs_current_insts = a.cs_current_insts ++ [ai] /\ a1.cs_current_bb = a.cs_current_bb` by
    fs[Abbr `b0`, Abbr `bk`, peak_single_append_def] >>
  `all_blocks c = REVERSE a1.cs_blocks ++ [b0] ++ mids ++ [bk]` by
    simp[all_blocks_def, Abbr `bk`, REVERSE_APPEND] >>
  `added_labels a1 b = MAP (\bb. bb.bb_label) mids ++ [bk.bb_label]` by simp[] >>
  drule_all peak_copy_avoids_entry >> strip_tac >>
  qexistsl_tac [`b0`, `mids`, `bk`] >> simp[] >> reverse conj_tac
  >- (`all_blocks b = REVERSE a1.cs_blocks ++
        [<|bb_label := a1.cs_current_bb; bb_instructions := a1.cs_current_insts ++ tail|>] ++
        (mids ++ [<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>])` by
        simp[all_blocks_def, Abbr `b0`, REVERSE_APPEND, APPEND_ASSOC] >>
      qpat_x_assum `all_blocks b = _` (mp_tac o MATCH_MP extend_copy_slices_prefix) >>
      simp[MAP_APPEND, DROP_APPEND, DROP_LENGTH_TOO_LONG, TAKE_LENGTH_APPEND, ADD1]) >>
  simp[peak_restore_region_def] >>
  reverse conj_tac
  >- (strip_tac >> simp[EVERY_MEM] >> fs[EVERY_MEM, SUBSET_DEF, MEM_MAP] >>
      metis_tac[compiler_labels_future_antimono, SUBSET_DEF]) >>
  `EVERY (\i. ~MEM i.inst_opcode [JMP; JNZ; DJMP]) b.cs_current_insts` by
    fs[peak_copy_step_def] >>
  `EVERY (\i. extend_window_targets i = []) bk.bb_instructions` by
    (simp[EVERY_MEM] >> rpt strip_tac >> irule peak_window_targets_branch_free >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  irule peak_extend_cross_witness >> fs[] >>
  qpat_assum `all_blocks c = _` (fn th => fs[th]) >>
  qpat_assum `added_insts a1 b = _` (fn th => fs[th, EVERY_MEM]) >>
  qpat_assum `added_labels a1 b = MAP _ _ ++ [bk.bb_label]` (fn th => fs[th]) >>
  metis_tac[]
QED

Theorem peak_scratch_layout[local]:
  peak_emit_step {} a a1 /\ peak_copy_step a1 b /\ n < a1.cs_next_var /\
  peak_single_append a a1 ai /\ peak_single_append b c ri /\
  ai.inst_opcode = DALLOCA /\ ai.inst_outputs = [STRING #"%" (toString n)] /\
  ri.inst_opcode = SETFMP /\ ri.inst_operands = [Var (STRING #"%" (toString n))] /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
    (extend_window_targets i)) (state_insts a) ==>
  ?b0 mids bk. b0.bb_label = a.cs_current_bb /\ bk.bb_label = b.cs_current_bb /\
    peak_restore_region a c b0 (LENGTH a.cs_current_insts) mids bk (LENGTH b.cs_current_insts) /\
    extend_copy_slices a1 b =
      if b0 = bk then
        [TAKE (LENGTH b.cs_current_insts - SUC (LENGTH a.cs_current_insts))
           (DROP (SUC (LENGTH a.cs_current_insts)) b0.bb_instructions)]
      else DROP (SUC (LENGTH a.cs_current_insts)) b0.bb_instructions ::
           MAP (\bb. bb.bb_instructions) mids ++ [TAKE (LENGTH b.cs_current_insts) bk.bb_instructions]
Proof
  strip_tac >> Cases_on `b.cs_current_bb = a1.cs_current_bb`
  >- metis_tac[peak_scratch_same_layout] >>
  `EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a1.cs_next_label)
    (extend_window_targets i)) (state_insts a1)` by
    metis_tac[peak_window_target_guard, NOT_IN_EMPTY] >>
  `compile_state_ok a1 /\ a.cs_next_label <= a1.cs_next_label` by fs[peak_emit_step_def] >>
  drule_all peak_scratch_cross_layout >> strip_tac >>
  qexistsl_tac [`b0`,`mids`,`bk`] >> fs[peak_single_append_def] >> metis_tac[]
QED

Theorem peak_scratch_region[local]:
  peak_emit_step {} a a1 /\ peak_copy_step a1 b /\ peak_emit_step {} b c /\
  peak_single_append a a1 ai /\ peak_single_append b c ri /\ n < a1.cs_next_var /\
  ai.inst_opcode = DALLOCA /\ ai.inst_outputs = [STRING #"%" (toString n)] /\
  ri.inst_opcode = SETFMP /\ ri.inst_operands = [Var (STRING #"%" (toString n))] ==>
  peak_region_step window {} a c
Proof
  strip_tac >>
  `peak_emit_step {} a c /\ compile_state_ok c` by
    (fs[peak_copy_step_def] >>
     metis_tac[peak_emit_step_compose, peak_emit_step_def]) >>
  simp[peak_region_step_def] >> strip_tac >>
  drule_all peak_scratch_layout >> strip_tac >>
  `MEM b0 (all_blocks c) /\ MEM bk (all_blocks c)` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all peak_scratch_positions >> strip_tac >> fs[] >>
      `bb = b0` by metis_tac[peak_new_position_data, peak_blocks_same_label] >>
      disj2_tac >> qexistsl_tac [`mids`, `bk`, `LENGTH b.cs_current_insts`] >>
      fs[peak_restore_region_def]) >>
  rpt gen_tac >> strip_tac >>
  drule_all peak_scratch_positions >> strip_tac >> fs[] >>
  rename1 `peak_new_position a c rest _` >>
  `rest = bk` by metis_tac[peak_new_position_data, peak_blocks_same_label] >>
  qexistsl_tac [`b0`, `LENGTH a.cs_current_insts`, `mids`] >>
  fs[peak_restore_region_def]
QED

Theorem peak_copy_action_result[local]:
  peak_copy_action m /\ compile_state_ok a /\ m a = (x,b) ==>
  peak_copy_step a b /\ compile_state_ok b
Proof
  simp[peak_copy_action_def] >> metis_tac[peak_copy_step_def, peak_emit_step_def, pairTheory.SND]
QED

Theorem peak_scratch_window_frame[local]:
  compile_state_ok a /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
    (extend_window_targets i)) (state_insts a) /\
  compile_alloc_dynamic sz a = (Var v,a1) /\ copy a1 = (x,b) /\
  emit_void SETFMP [Var v] b = (y,c) /\
  peak_copy_action copy /\ extend_copy_emits copy /\
  extend_copy_output_frame [] a1 b ==>
  ?b0 mids bk. b0.bb_label = a.cs_current_bb /\ bk.bb_label = b.cs_current_bb /\
    peak_restore_region a c b0 (LENGTH a.cs_current_insts) mids bk (LENGTH b.cs_current_insts) /\
    peak_new_position a c b0 (LENGTH a.cs_current_insts) /\
    (EL (LENGTH a.cs_current_insts) b0.bb_instructions).inst_outputs = [v] /\
    TAKE (LENGTH a.cs_current_insts) b0.bb_instructions = a.cs_current_insts /\
    (EL (LENGTH a.cs_current_insts) b0.bb_instructions).inst_operands = [sz] /\
    added_insts a c =
      [EL (LENGTH a.cs_current_insts) b0.bb_instructions] ++
      inl_restore_interior b0 (LENGTH a.cs_current_insts) mids bk (LENGTH b.cs_current_insts) ++
      [EL (LENGTH b.cs_current_insts) bk.bb_instructions] /\
    extend_copy_output_frame [] a c /\
    extend_copy_window_frame a c v
      (extend_copy_window_slices b0 (LENGTH a.cs_current_insts) mids bk
        (LENGTH b.cs_current_insts))
Proof
  strip_tac >> drule_all peak_alloc_append >> strip_tac >>
  `compile_state_ok a1` by fs[peak_emit_step_def] >>
  drule_all peak_copy_action_result >> strip_tac >>
  drule_all peak_restore_append >> strip_tac >>
  `a1.cs_next_var = a.cs_next_var + 1` by
    gvs[compile_alloc_dynamic_def, emit_op_def, comp_bind_def, comp_ignore_bind_def,
        fresh_id_def, fresh_var_def, emit_def, comp_return_def] >>
  `not_fresh_at a1 v` by (fs[] >> metis_tac[fresh_output_props]) >>
  `extend_copy_window_frame a1 b v (extend_copy_slices a1 b)` by
    metis_tac[extend_copy_window_frame_from_emit] >>
  `extend_pointer_output_frame [] a a1 /\ extend_pointer_output_frame [] b c` by
    (`extend_pointer_outputs [] (compile_alloc_dynamic sz) /\
       extend_pointer_outputs [] (emit_void SETFMP [Var v])` by
       (rpt conj_tac >> irule extend_pointer_outputs_from_copy >>
        simp[compile_alloc_dynamic_def]) >>
     fs[extend_pointer_outputs_def] >> metis_tac[pairTheory.SND]) >>
  `cs_extends a1 b /\ cs_extends b c` by fs[peak_copy_step_def, peak_emit_step_def] >>
  `extend_copy_window_frame a b v (extend_copy_slices a1 b)` by
    metis_tac[extend_copy_window_frame_prepend, EVERY_DEF] >>
  `cs_extends a b` by metis_tac[cs_extends_trans, peak_emit_step_def] >>
  `extend_copy_window_frame a c v (extend_copy_slices a1 b)` by
    metis_tac[extend_copy_window_frame_append, EVERY_DEF] >>
  mp_tac (Q.INST
    [`n` |-> `a.cs_next_var`,
     `ai` |-> `mk_inst a.cs_next_id DALLOCA [sz] [STRING #"%" (toString a.cs_next_var)]`,
     `ri` |-> `mk_inst b.cs_next_id SETFMP [Var (STRING #"%" (toString a.cs_next_var))] []`]
    peak_scratch_layout) >>
  gvs[mk_inst_def] >> strip_tac >>
  `MEM bk (all_blocks c)` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  `bk = <|bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts|>` by
    (irule peak_blocks_same_label >>
     conj_tac >- fs[peak_single_append_def] >>
     qexists_tac `c` >> fs[peak_emit_step_def, all_blocks_def]) >>
  `(EL (LENGTH b.cs_current_insts) bk.bb_instructions).inst_operands =
     [Var (STRING #"%" (toString a.cs_next_var))]` by
    fs[peak_single_append_def, EL_APPEND_EQN, mk_inst_def] >>
  `(EL (LENGTH a.cs_current_insts) b0.bb_instructions).inst_outputs =
     [STRING #"%" (toString a.cs_next_var)]` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM] >>
  `peak_new_position a c b0 (LENGTH a.cs_current_insts)` by
    (irule peak_new_position_intro >> simp[] >>
     fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def,
        compile_state_ok_def, MEM_MAP] >> metis_tac[]) >>
  `compile_state_ok c /\ cs_extends a a1 /\ cs_extends a1 c` by
    metis_tac[peak_emit_step_def, cs_extends_trans] >>
  `MEM b0 (all_blocks c)` by fs[peak_new_position_def] >>
  `?tail. b0.bb_instructions = a1.cs_current_insts ++ tail` by
    (`a1.cs_current_bb = a.cs_current_bb` by fs[peak_single_append_def] >>
     `MEM <| bb_label := a1.cs_current_bb; bb_instructions := a1.cs_current_insts |>
          (all_blocks a1)` by simp[all_blocks_def] >>
     drule_all peak_block_extension >> strip_tac >> fs[] >>
     `new = b0` by metis_tac[peak_blocks_same_label] >>
     metis_tac[]) >>
  `EL (LENGTH a.cs_current_insts) b0.bb_instructions =
    mk_inst a.cs_next_id DALLOCA [sz] [STRING #"%" (toString a.cs_next_var)]` by
    (qpat_x_assum `b0.bb_instructions = a1.cs_current_insts ++ _` SUBST1_TAC >>
     qpat_assum `peak_single_append a a1 _`
       (strip_assume_tac o REWRITE_RULE [peak_single_append_def]) >>
     qpat_x_assum `a1.cs_current_insts = _` SUBST1_TAC >>
     simp[GSYM APPEND_ASSOC, EL_APPEND_EQN, mk_inst_def]) >>
  `EL (LENGTH b.cs_current_insts) bk.bb_instructions =
    mk_inst b.cs_next_id SETFMP [Var (STRING #"%" (toString a.cs_next_var))] []` by
    fs[peak_single_append_def, EL_APPEND_EQN, mk_inst_def] >>
  `added_insts a a1 = [mk_inst a.cs_next_id DALLOCA [sz] [STRING #"%" (toString a.cs_next_var)]] /\
   added_insts b c = [mk_inst b.cs_next_id SETFMP [Var (STRING #"%" (toString a.cs_next_var))] []]` by
    (simp[mk_inst_def] >> metis_tac[peak_single_append_added]) >>
  `added_insts a1 b = inl_restore_interior b0 (LENGTH a.cs_current_insts) mids bk
    (LENGTH b.cs_current_insts)` by
    (PURE_REWRITE_TAC [GSYM extend_copy_window_slices_flat] >>
     qpat_assum `cs_extends a1 b` (mp_tac o MATCH_MP extend_copy_slices_flat) >>
     qpat_assum `extend_copy_slices a1 b = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac std_ss [extend_copy_window_slices_def, APPEND] >> metis_tac[]) >>
  `extend_copy_output_frame [] a a1 /\ extend_copy_output_frame [] b c` by
    (`extend_copy_outputs [] (compile_alloc_dynamic sz) /\
      extend_copy_outputs [] (emit_void SETFMP [Var (STRING #"%" (toString a.cs_next_var))])` by
       simp[compile_alloc_dynamic_def] >>
     qpat_x_assum `extend_copy_outputs [] (compile_alloc_dynamic _)`
       (strip_assume_tac o SIMP_RULE std_ss [extend_copy_outputs_def, EVERY_DEF]) >>
     qpat_x_assum `extend_copy_outputs [] (emit_void _ _)`
       (strip_assume_tac o SIMP_RULE std_ss [extend_copy_outputs_def, EVERY_DEF]) >>
     metis_tac[pairTheory.SND]) >>
  qexistsl_tac [`b0`,`mids`,`bk`] >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (qpat_x_assum `b0.bb_instructions = a1.cs_current_insts ++ _` SUBST1_TAC >>
      qpat_assum `peak_single_append a a1 _`
        (strip_assume_tac o REWRITE_RULE [peak_single_append_def]) >>
      qpat_x_assum `a1.cs_current_insts = _` SUBST1_TAC >>
      simp[GSYM APPEND_ASSOC, TAKE_APPEND1]) >>
  conj_tac >- simp[mk_inst_def] >>
  conj_tac
  >- (qsuff_tac `added_insts a c = (added_insts a a1 ++ added_insts a1 b) ++ added_insts b c`
      >- asm_simp_tac std_ss [GSYM APPEND_ASSOC, APPEND] >>
      qpat_assum `cs_extends a b` (fn th =>
        qpat_assum `cs_extends b c` (fn th' =>
          PURE_ONCE_REWRITE_TAC [MATCH_MP added_insts_append (CONJ th th')])) >>
      qpat_assum `cs_extends a a1` (fn th =>
        qpat_assum `cs_extends a1 b` (fn th' =>
          PURE_ONCE_REWRITE_TAC [MATCH_MP added_insts_append (CONJ th th')])) >>
      REFL_TAC) >>
  conj_tac
  >- (irule extend_copy_output_frame_compose >> simp[] >> qexists_tac `b` >> simp[] >>
      irule extend_copy_output_frame_compose >> simp[] >> qexists_tac `a1` >> simp[]) >>
  qpat_assum `extend_copy_window_frame a c _ (extend_copy_slices a1 b)` mp_tac >>
  qpat_assum `extend_copy_slices a1 b = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp_tac std_ss [extend_copy_window_slices_def, APPEND] >> metis_tac[]
QED

Theorem peak_scratch_copy_action[local]:
  compile_state_ok a /\ (!scratch. peak_copy_action (copy scratch)) ==>
  peak_region_step window {} a
    (SND ((do scratch <- compile_alloc_dynamic sz;
              copy scratch;
              emit_void SETFMP [scratch]
           od) a))
Proof
  strip_tac >> Cases_on `compile_alloc_dynamic sz a` >>
  rename1 `compile_alloc_dynamic sz a = (scratch,a1)` >>
  drule_all peak_alloc_append >> strip_tac >>
  qpat_x_assum `scratch = _` SUBST_ALL_TAC >>
  qabbrev_tac `v = STRING #"%" (toString a.cs_next_var)` >>
  `compile_state_ok a1` by fs[peak_emit_step_def] >>
  `peak_copy_action (copy (Var v))` by simp[] >>
  Cases_on `copy (Var v) a1` >> rename1 `copy (Var v) a1 = (_,b)` >>
  drule_all peak_copy_action_result >> strip_tac >>
  Cases_on `emit_void SETFMP [Var v] b` >> rename1 `emit_void SETFMP [Var v] b = (_,c)` >>
  drule_all peak_restore_append >> strip_tac >>
  simp[comp_bind_def, comp_ignore_bind_def] >>
  irule peak_scratch_region >>
  qexistsl_tac [`a1`, `mk_inst a.cs_next_id DALLOCA [sz] [v]`, `b`,
                `a.cs_next_var`, `mk_inst b.cs_next_id SETFMP [Var v] []`] >>
  simp[mk_inst_def, Abbr `v`]
QED

Theorem peak_extend_after_prefix[local]:
  compile_state_ok a ==>
  peak_region_step window {} a
    (SND ((do scratch <- compile_alloc_dynamic (FST sz_src);
              (do peak_extend_stage_copy ce (SND sz_src) sty elem (FST sz_src) scratch;
                  peak_extend_finish_copy ce dst loc elem cap scratch od);
              emit_void SETFMP [scratch]
           od) a))
Proof
  strip_tac >> ho_match_mp_tac peak_scratch_copy_action >>
  simp[peak_copy_action_ignore_bind]
QED

Theorem peak_extend_prefix_outputs[local,simp]:
  extend_copy_outputs reserved
    (do src <- unwrap_value ce vv; size <- peak_extend_size ce elem src; return (size,src) od)
Proof
  simp[peak_extend_size_def] >> split_extend_copy_outputs
QED

Theorem peak_extend_array_outputs:
  extend_copy_outputs reserved (compile_extend_array ce dst loc elem cap sty vv)
Proof
  simp[peak_extend_array_split, compile_alloc_dynamic_def] >> split_extend_copy_outputs
QED

Triviality peak_extend_size_shape:
  shape_mode_step F F compiler_label (\st. plain_operand st src)
    (peak_extend_size ce elem src) (\op st. plain_operand st op)
Proof
  simp[peak_extend_size_def] >>
  rpt (FIRST [GEN_TAC >> BETA_TAC,
              irule shape_step_bind_mode >>
              qexists_tac `\op st. plain_operand st op` >> CONJ_TAC]) >>
  qmatch_goalsub_abbrev_tac `shape_mode_step F F compiler_label pre (emit_op opc ops) _` >>
  mp_tac (Q.SPECL [`F`, `K T`, `opc`, `ops`]
    (Q.INST [`static` |-> `F`] loweringShapePropsTheory.shape_step_emit_op_plain_mode)) >>
  (impl_tac THENL
   [simp[Abbr `opc`, Abbr `ops`, shape_mode_stable_def, lowered_inst_mode_ok_def, mk_inst_def,
           unitShapeDefsTheory.raw_opcode_ok_def, unitShapeDefsTheory.inst_shape_ok_def,
           unitShapeDefsTheory.is_read0_opcode_def, unitShapeDefsTheory.label_positions_ok_def,
           inst_jump_labels_ok_def, is_terminator_def, is_param_opcode_def,
           plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
           unitShapeDefsTheory.operand_case_not_label] >>
    simp[Abbr `pre`, plain_operand_def] >>
    Cases_on `x` >> simp[stackPlanTypesTheory.is_label_operand_def],
    simp[Abbr `ops`, Abbr `pre`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]])
QED

Triviality peak_extend_prefix_shape:
  shape_mode_step F F compiler_label
    (\st. loweringShapeProps$cenv_shape_mode_ok F st ce /\
          loweringShapeProps$value_shape_ok st vv)
    (do src <- unwrap_value ce vv;
        size <- peak_extend_size ce elem src;
        return (size,src)
     od) (\res st. plain_operand st (FST res) /\ plain_operand st (SND res))
Proof
  irule shape_step_bind_mode >> qexists_tac `\op st. plain_operand st op` >>
  simp[loweringShapePropsTheory.unwrap_value_shape_mode] >> qx_gen_tac `src` >>
  irule shape_step_bind_mode >>
  qexists_tac `\op st. plain_operand st op /\ plain_operand st src` >>
  simp[shape_step_return_mode] >>
  mp_tac peak_extend_size_shape >>
  simp[shape_mode_step_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >> first_x_assum drule_all >> strip_tac >>
  simp[] >> metis_tac[plain_operand_mono_mode]
QED

Triviality peak_extend_after_prefix_assignment:
  (!v. src = Var v \/ sz = Var v \/ dst = Var v \/
       ce.ce_imm_alloca = SOME (Var v) ==> input v) ==>
  peak_copy_assignment_action allowed pending [] input (\_. input)
    (do scratch <- compile_alloc_dynamic sz;
        (do peak_extend_stage_copy ce src sty elem sz scratch;
            peak_extend_finish_copy ce dst loc elem cap scratch od);
        emit_void SETFMP [scratch]
     od)
Proof
  strip_tac >> simp[compile_alloc_dynamic_def] >>
  irule peak_copy_assignment_op_bind >> simp[] >>
  gen_tac >> irule peak_copy_assignment_forget >> simp[] >>
  irule peak_copy_assignment_keep_ignore >> conj_tac
  >- (irule peak_copy_assignment_keep_ignore >> conj_tac
      >- (irule peak_extend_stage_copy_assignment >> metis_tac[]) >>
      irule peak_extend_finish_copy_assignment >> metis_tac[]) >>
  irule peak_copy_assignment_emit_void >> simp[]
QED

Definition peak_window_assignment_def:
  peak_window_assignment ready opening j mids closing r <=>
    ?labels. !bb. bb = opening \/ MEM bb mids \/ bb = closing ==>
      extend_copy_block_assignment labels
        (if bb = opening then not_fresh_at ready else labels bb.bb_label)
        (if bb = opening then j else 0)
        (if bb = closing then SUC r else LENGTH bb.bb_instructions) bb
End

Triviality peak_window_assignment_append:
  peak_window_assignment ready opening j mids closing r /\
  (opening = closing <=> opening' = closing') /\
  (opening <> closing ==> opening' = opening) /\
  closing'.bb_label = closing.bb_label /\
  closing'.bb_instructions = closing.bb_instructions ++ tail /\
  r < LENGTH closing.bb_instructions /\
  ~MEM closing mids /\ ~MEM closing' mids ==>
  peak_window_assignment ready opening' j mids closing' r
Proof
  simp[peak_window_assignment_def] >> strip_tac >>
  qexists_tac `labels` >> gen_tac >> strip_tac
  >- (Cases_on `opening = closing` >> fs[] >>
      first_x_assum (qspec_then `opening` mp_tac) >> simp[] >>
      simp[extend_copy_block_assignment_def, EL_APPEND_EQN,
           extend_copy_assigned_at_append, DECIDE ``k < SUC r /\ r < n ==> SUC k <= n``,
           DECIDE ``k < SUC r /\ r < n ==> k < n``] >> metis_tac[])
  >- (Cases_on `opening = closing` >> fs[] >>
      first_x_assum (qspec_then `bb` mp_tac) >> simp[] >> metis_tac[]) >>
  first_x_assum (qspec_then `closing` mp_tac) >>
  Cases_on `opening = closing` >> fs[] >>
  simp[extend_copy_block_assignment_def, EL_APPEND_EQN,
       extend_copy_assigned_at_append, DECIDE ``k < SUC r /\ r < n ==> SUC k <= n``,
       DECIDE ``k < SUC r /\ r < n ==> k < n``] >> metis_tac[]
QED

Triviality peak_copy_assignment_window:
  peak_copy_assignment {} pending (not_fresh_at ready) output ready restored /\
  compile_state_ok ready /\
  peak_restore_region ready restored opening (LENGTH ready.cs_current_insts) mids closing r /\
  opening.bb_label = ready.cs_current_bb /\
  peak_new_position ready restored opening (LENGTH ready.cs_current_insts) ==>
  peak_window_assignment ready opening (LENGTH ready.cs_current_insts) mids closing r
Proof
  strip_tac >>
  `MEM opening (all_blocks restored) /\ MEM closing (all_blocks restored) /\
    EVERY (\bb. MEM bb (all_blocks restored)) mids /\ r < LENGTH closing.bb_instructions` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  `opening = closing ==> mids = []` by
    (Cases_on `opening = closing` >>
     fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def]) >>
  `!bb. opening <> closing /\ (MEM bb mids \/ bb = closing) ==>
          bb.bb_label <> ready.cs_current_bb /\ ~MEM bb ready.cs_blocks` by
    (gen_tac >> disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
     `bb.bb_label IN compiler_labels_future ready.cs_next_label` by
       (fs[peak_restore_region_def, EVERY_MEM] >> metis_tac[]) >>
     fs[compile_state_ok_def, bound_labels_def, DISJOINT_ALT, MEM_MAP] >> metis_tac[]) >>
  simp[peak_window_assignment_def] >>
  qpat_x_assum `peak_copy_assignment _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [peak_copy_assignment_def, LET_THM]) >>
  qexists_tac `labels` >>
  rpt gen_tac >> disch_then assume_tac >> simp[extend_copy_block_assignment_def] >>
  rpt gen_tac >> strip_tac >>
  `bb <> opening ==> bb.bb_label <> ready.cs_current_bb /\ ~MEM bb ready.cs_blocks` by
    (strip_tac >> qpat_x_assum `!bb. opening <> closing /\ _ ==> _` match_mp_tac >>
     metis_tac[MEM]) >>
  `MEM bb (all_blocks restored)` by
    (qpat_x_assum `EVERY _ mids` (assume_tac o REWRITE_RULE [EVERY_MEM]) >>
     metis_tac[]) >>
  `k < LENGTH bb.bb_instructions` by
    (Cases_on `bb = closing` >> fs[] >> decide_tac) >>
  `~MEM bb ready.cs_blocks` by metis_tac[peak_new_position_data] >>
  `peak_new_position ready restored bb k` by
    (irule peak_new_position_intro >> simp[] >>
     Cases_on `bb = opening` >> fs[]) >>
  qpat_x_assum `!bb k. peak_new_position _ _ bb k ==> _` (drule_then strip_assume_tac) >>
  Cases_on `bb = opening` >> fs[] >> metis_tac[]
QED

Theorem peak_compile_extend_array_emission[local]:
  compile_state_ok st /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
    (extend_window_targets i)) (state_insts st) /\
  compile_extend_array ce dst loc elem cap sty vv st = (x,c) ==>
  !closing r. peak_new_position st c closing r /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids root ready. peak_restore_region st c opening a mids closing r /\
      peak_new_position st c opening a /\
      (EL a opening.bb_instructions).inst_outputs = [root] /\
      cs_extends st ready /\ st.cs_next_var <= ready.cs_next_var /\
      opening.bb_label = ready.cs_current_bb /\
      TAKE a opening.bb_instructions = ready.cs_current_insts /\
      (shape_base_state st /\ loweringShapeProps$cenv_shape_mode_ok F st ce /\
       loweringShapeProps$value_shape_ok st vv ==>
       shape_base_state ready /\
       !w. MEM (Var w) (EL a opening.bb_instructions).inst_operands ==>
           not_fresh_at ready w) /\
      added_insts ready c =
        [EL a opening.bb_instructions] ++ inl_restore_interior opening a mids closing r ++
        [EL r closing.bb_instructions] /\
      extend_copy_output_frame [] ready c /\
      extend_copy_window_frame st c root (extend_copy_window_slices opening a mids closing r) /\
      (shape_base_state st /\ loweringShapeProps$cenv_shape_mode_ok F st ce /\
       loweringShapeProps$value_shape_ok st vv /\ plain_operand st dst ==>
       peak_window_assignment ready opening a mids closing r)
Proof
  strip_tac >>
  qabbrev_tac `prefix = do src <- unwrap_value ce vv;
                      size <- peak_extend_size ce elem src; return (size,src) od` >>
  qpat_x_assum `compile_extend_array _ _ _ _ _ _ _ _ = _` mp_tac >>
  rewrite_tac[peak_extend_array_split] >>
  qpat_assum `Abbrev (prefix = _)` (fn th => PURE_ONCE_REWRITE_TAC
    [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `prefix st` >> rename1 `prefix st = (sz_src,a)` >>
  qabbrev_tac `copy = \scratch.
    do peak_extend_stage_copy ce (SND sz_src) sty elem (FST sz_src) scratch;
       peak_extend_finish_copy ce dst loc elem cap scratch od` >>
  qpat_assum `Abbrev (copy = _)` (fn th => PURE_ONCE_REWRITE_TAC
    [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[comp_bind_def] >>
  Cases_on `compile_alloc_dynamic (FST sz_src) a` >>
  rename1 `compile_alloc_dynamic (FST sz_src) a = (scratch,a1)` >>
  Cases_on `copy scratch a1` >> rename1 `copy scratch a1 = (value,b)` >>
  fs[comp_ignore_bind_def, comp_bind_def] >> strip_tac >>
  `peak_copy_action prefix /\ extend_copy_outputs [] prefix` by simp[Abbr `prefix`] >>
  `peak_copy_step st a /\ compile_state_ok a` by metis_tac[peak_copy_action_result] >>
  `peak_emit_step {} st a` by fs[peak_copy_step_def] >>
  `EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
      (extend_window_targets i)) (state_insts a)` by
    metis_tac[peak_window_target_guard, NOT_IN_EMPTY] >>
  drule_all peak_alloc_append >> strip_tac >>
  qpat_x_assum `scratch = _` SUBST_ALL_TAC >>
  qabbrev_tac `v = STRING #"%" (toString a.cs_next_var)` >>
  `a1.cs_next_var = a.cs_next_var + 1` by
    gvs[compile_alloc_dynamic_def, emit_op_def, comp_bind_def, comp_ignore_bind_def,
        fresh_id_def, fresh_var_def, emit_def, comp_return_def] >>
  `compile_state_ok a1` by fs[peak_emit_step_def] >>
  `peak_copy_action (copy (Var v)) /\ extend_copy_emits (copy (Var v)) /\
    extend_copy_outputs [] (copy (Var v))` by
    simp[Abbr `copy`, peak_copy_action_ignore_bind, extend_copy_emits_ignore,
         extend_copy_outputs_ignore, peak_copy_action_bind, extend_copy_emits_bind,
         extend_copy_outputs_bind] >>
  `peak_copy_step a1 b /\ compile_state_ok b` by metis_tac[peak_copy_action_result] >>
  drule_all peak_restore_append >> strip_tac >>
  `extend_copy_output_frame [] st a /\ extend_copy_output_frame [] a1 b` by
    (fs[extend_copy_outputs_def] >> metis_tac[pairTheory.SND]) >>
  `cs_extends st a /\ st.cs_next_var <= a.cs_next_var /\ cs_extends a1 b` by
    fs[extend_copy_output_frame_def, ci_mono_def] >>
  drule_all peak_scratch_window_frame >> strip_tac >>
  `extend_pointer_output_frame [] st a` by
    (`extend_pointer_outputs [] prefix` by metis_tac[extend_pointer_outputs_from_copy] >>
     fs[extend_pointer_outputs_def] >> metis_tac[pairTheory.SND]) >>
  `extend_copy_window_frame st c v
      (extend_copy_window_slices b0 (LENGTH a.cs_current_insts) mids bk
        (LENGTH b.cs_current_insts))` by
    metis_tac[extend_copy_window_frame_prepend, peak_emit_step_def, EVERY_DEF, cs_extends_trans] >>
  rpt gen_tac >> strip_tac >>
  `compile_state_ok c /\ cs_extends b c /\ cs_extends a c` by
    (fs[peak_emit_step_def] >> metis_tac[cs_extends_trans]) >>
  `peak_new_position a c closing r` by
    (CCONTR_TAC >> drule_all peak_new_position_split >> strip_tac >>
     drule_all peak_copy_no_critical_position >> fs[]) >>
  mp_tac (Q.INST
    [`ai` |-> `mk_inst a.cs_next_id DALLOCA [FST (sz_src : operand # operand)] [v]`,
     `ri` |-> `mk_inst b.cs_next_id SETFMP [Var v] []`,
     `bb` |-> `closing`, `j` |-> `r`] peak_scratch_positions) >>
  simp[mk_inst_def] >> strip_tac >>
  `MEM bk (all_blocks c)` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  `closing = bk` by
    metis_tac[peak_new_position_data, peak_blocks_same_label] >>
  `peak_new_position st c b0 (LENGTH a.cs_current_insts)` by
    metis_tac[peak_new_position_lift_later] >>
  `shape_base_state st /\ loweringShapeProps$cenv_shape_mode_ok F st ce /\
   loweringShapeProps$value_shape_ok st vv ==>
   shape_base_state a /\ plain_operand a (FST sz_src) /\ plain_operand a (SND sz_src)` by
    (strip_tac >>
     mp_tac peak_extend_prefix_shape >>
     qpat_assum `Abbrev (prefix = _)` (fn th => PURE_ONCE_REWRITE_TAC
       [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     simp[shape_mode_step_def, shape_state_def] >>
     disch_then (qspecl_then [`st`,`sz_src`,`a`] mp_tac) >> simp[]) >>
  qexistsl_tac [`b0`,`LENGTH a.cs_current_insts`,`mids`,`v`,`a`] >> simp[] >>
  conj_tac
  >- (`st.cs_next_label <= a.cs_next_label` by fs[peak_emit_step_def] >>
      drule compiler_labels_future_antimono >> strip_tac >>
      fs[peak_restore_region_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  conj_tac >- (strip_tac >> res_tac >> fs[plain_operand_def]) >>
  strip_tac >> res_tac >>
  `!w. FST sz_src = Var w \/ SND sz_src = Var w \/ dst = Var w \/
       ce.ce_imm_alloca = SOME (Var w) ==> not_fresh_at a w` by
    (fs[plain_operand_def, loweringShapePropsTheory.cenv_shape_mode_ok_def] >>
     metis_tac[not_fresh_at_mono]) >>
  `peak_copy_assignment {} (\_ _. F) (not_fresh_at a) (not_fresh_at a) a c` by
    (mp_tac (Q.INST [`src` |-> `SND (sz_src : operand # operand)`,
                     `sz` |-> `FST (sz_src : operand # operand)`,
                     `input` |-> `not_fresh_at a`,
                     `allowed` |-> `{} : string set`,
                     `pending` |-> `\(_ : string) (_ : string). F`]
                   peak_extend_after_prefix_assignment) >>
     impl_tac >- metis_tac[] >>
     simp[peak_copy_assignment_action_def, LET_THM, comp_bind_def] >>
     disch_then (qspec_then `a` mp_tac) >>
     qpat_assum `Abbrev (copy = _)` (fn th => PURE_ONCE_REWRITE_TAC
       [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     simp[comp_ignore_bind_def, comp_bind_def]) >>
  metis_tac[peak_copy_assignment_window]
QED

Theorem peak_compile_extend_array_window_frame:
  compile_state_ok st /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
    (extend_window_targets i)) (state_insts st) /\
  compile_extend_array ce dst loc elem cap sty vv st = (x,c) ==>
  !closing r. peak_new_position st c closing r /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids root. peak_restore_region st c opening a mids closing r /\
      peak_new_position st c opening a /\
      (EL a opening.bb_instructions).inst_outputs = [root] /\
      extend_copy_window_frame st c root (extend_copy_window_slices opening a mids closing r)
Proof
  metis_tac[peak_compile_extend_array_emission]
QED

Theorem peak_compile_extend_array_decode:
  compile_state_ok st /\ shape_base_state st /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
    (extend_window_targets i)) (state_insts st) /\
  compile_extend_array ce dst loc elem cap sty vv st = (x,c) /\
  func.fn_blocks = all_blocks c ==>
  !closing r. peak_new_position st c closing r /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids. peak_restore_region st c opening a mids closing r /\
                    extend_decode_window_ok func opening a mids closing r
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all peak_compile_extend_array_window_frame >> strip_tac >>
  qexistsl_tac [`opening`, `a`, `mids`] >> simp[] >>
  irule extend_decode_window_from_slices >> simp[] >>
  rpt strip_tac >> gvs[] >>
  `EVERY (extend_copy_asserts (pointer_derived_vars func {root}))
    (extend_copy_window_slices opening a mids closing r)` suffices_by
    simp[extend_copy_window_slices_def] >>
  irule extend_copy_window_frame_asserts >> conj_tac
  >- (rpt strip_tac >> irule extend_copy_window_slices_mem >>
      fs[peak_restore_region_def] >> metis_tac[]) >>
  qexistsl_tac [`st`, `c`] >> simp[] >>
  `extend_copy_outputs [] (compile_extend_array ce dst loc elem cap sty vv)` by
    simp[peak_extend_array_outputs] >>
  `cs_extends st c` by
    (fs[extend_copy_outputs_def, extend_copy_output_frame_def, ci_mono_def] >>
     metis_tac[pairTheory.SND]) >>
  drule state_insts_cs_extends >> strip_tac >>
  simp[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat, GSYM state_insts_def,
       MEM_APPEND] >>
  fs[shape_base_state_def] >> metis_tac[]
QED

Theorem peak_compile_extend_array_step:
  compile_state_ok st /\ compile_extend_array cenv dst loc elem cap src_ty src_vv st = (x,st') ==>
  peak_region_step window {} st st'
Proof
  strip_tac >>
  `peak_open_region_step window {} {} st
     (SND (compile_extend_array cenv dst loc elem cap src_ty src_vv st))` suffices_by
    simp[peak_region_step_close] >>
  rewrite_tac[peak_extend_array_split] >> irule peak_region_step_bind >>
  reverse conj_tac
  >- (irule peak_copy_step_to_region_step >>
      metis_tac[peak_copy_action_def, peak_extend_prefix_action]) >>
  rpt strip_tac >> irule peak_region_step_open_empty >> simp[peak_extend_after_prefix]
QED

Definition peak_stmt_targets_def:
  peak_stmt_targets ce lc =
    {lbl | ce.ce_ctor_exit_label = SOME lbl} UNION
    (case lc of NoLoop => {} | InLoop brk cont => {brk;cont})
End

Theorem dalloca_windows_empty[simp]:
  dalloca_windows window []
Proof
  simp[dalloca_windows_def]
QED

Theorem dalloca_windows_without_dalloca:
  EVERY (\i. i.inst_opcode <> DALLOCA) insts ==>
  dalloca_windows window insts
Proof
  simp[EVERY_EL, dalloca_windows_def] >> metis_tac[]
QED

Theorem dalloca_windows_append:
  dalloca_windows window xs /\ dalloca_windows window ys ==>
  dalloca_windows window (xs ++ ys)
Proof
  rewrite_tac[dalloca_windows_def] >> rpt strip_tac >>
  Cases_on `j < LENGTH xs` >> fs[EL_APPEND_EQN]
  >- (qpat_x_assum `!j. j < LENGTH xs /\ _ ==> _`
        (qspec_then `j` mp_tac) >> simp[] >> strip_tac >>
      qexistsl_tac [`prefix`, `chunk`, `suffix ++ ys`, `k`] >>
      fs[APPEND_ASSOC]) >>
  `j - LENGTH xs < LENGTH ys` by decide_tac >>
  qpat_x_assum `!j. j < LENGTH ys /\ _ ==> _`
    (qspec_then `j - LENGTH xs` mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`xs ++ prefix`, `chunk`, `suffix`, `k`] >>
  fs[APPEND_ASSOC] >> decide_tac
QED

Definition compiler_dalloca_windows_def:
  compiler_dalloca_windows window st <=>
    dalloca_windows window st.cs_current_insts /\
    EVERY (\bb. dalloca_windows window bb.bb_instructions) st.cs_blocks
End

Definition preserves_dalloca_windows_def:
  preserves_dalloca_windows window m <=>
    !st x st'. compiler_dalloca_windows window st /\ m st = (x,st') ==>
      compiler_dalloca_windows window st'
End

Theorem dalloca_windows_return:
  preserves_dalloca_windows window (comp_return x)
Proof
  simp[preserves_dalloca_windows_def, comp_return_def]
QED

Theorem dalloca_windows_bind:
  preserves_dalloca_windows window m /\
  (!x. preserves_dalloca_windows window (f x)) ==>
  preserves_dalloca_windows window (comp_bind m f)
Proof
  rw[preserves_dalloca_windows_def, comp_bind_def] >>
  pairarg_tac >> gvs[] >> metis_tac[]
QED

Theorem dalloca_windows_emit:
  i.inst_opcode <> DALLOCA ==> preserves_dalloca_windows window (emit i)
Proof
  simp[compiler_dalloca_windows_def, preserves_dalloca_windows_def, emit_def] >>
  rpt strip_tac >> irule dalloca_windows_append >>
  asm_rewrite_tac[] >> irule dalloca_windows_without_dalloca >> simp[]
QED

Theorem dalloca_windows_new_block:
  preserves_dalloca_windows window (new_block label)
Proof
  simp[preserves_dalloca_windows_def, new_block_def, compiler_dalloca_windows_def]
QED

Theorem dalloca_windows_fresh:
  preserves_dalloca_windows window fresh_var /\
  preserves_dalloca_windows window fresh_id /\
  preserves_dalloca_windows window (fresh_label suffix)
Proof
  simp[preserves_dalloca_windows_def, compiler_dalloca_windows_def,
       fresh_var_def, fresh_id_def, fresh_label_def]
QED

Theorem dalloca_windows_initial:
  compiler_dalloca_windows window (initial_compile_state label)
Proof
  simp[compiler_dalloca_windows_def, initial_compile_state_def]
QED

Definition raw_call_dalloca_chunk_def:
  raw_call_dalloca_chunk chunk k <=>
    k = 1 /\
    ?size_id alloc_id copy_id x y call gas addr value rbuf rsz.
      chunk = [mk_inst size_id CALLDATASIZE [] [x];
               mk_inst alloc_id DALLOCA [Var x] [y];
               mk_inst copy_id CALLDATACOPY [Var y;Lit 0w;Var x] [];
               call] /\
      x <> y /\
      ((call.inst_opcode = CALL /\
        call.inst_operands = [gas;addr;value;Var y;Var x;rbuf;rsz]) \/
       (MEM call.inst_opcode [STATICCALL;DELEGATECALL] /\
        call.inst_operands = [gas;addr;Var y;Var x;rbuf;rsz]))
End

Theorem raw_call_dalloca_chunk_windows:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  raw_call_dalloca_chunk chunk 1 ==>
  dalloca_windows window chunk
Proof
  rewrite_tac[dalloca_windows_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  `j = 1` by
    (gvs[raw_call_dalloca_chunk_def] >>
     `j = 0 \/ j = 1 \/ j = 2 \/ j = 3` by decide_tac >>
     gvs[mk_inst_def]) >>
  qexistsl_tac [`[]`, `chunk`, `[]`, `1`] >> simp[]
QED

Theorem raw_call_dalloca_chunk_to_window:
  raw_call_dalloca_chunk chunk k /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = prefix ++ chunk ++ suffix /\
  s.vs_inst_idx = LENGTH prefix + k /\
  i = EL s.vs_inst_idx bb.bb_instructions ==>
  raw_call_dalloca_window fn i s
Proof
  rw[raw_call_dalloca_chunk_def] >>
  fs[raw_call_dalloca_window_def, EL_APPEND_EQN] >>
  qexistsl_tac [`LENGTH prefix`, `size_id`, `alloc_id`, `copy_id`,
                `x`, `y`, `call`, `gas`, `addr`, `value`, `rbuf`, `rsz`, `suffix`] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >> fs[ADD1]
QED

Theorem compile_raw_call_dalloca_chunk:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  compiler_dalloca_windows window sa /\
  compile_msg_data_to_memory sa = ((dp,dl),sb) /\
  ((opc = CALL /\ ops = [gas;addr;value;dp;dl;rbuf;rsz]) \/
   (MEM opc [STATICCALL;DELEGATECALL] /\ ops = [gas;addr;dp;dl;rbuf;rsz])) /\
  emit_op opc ops sb = (result,sc) ==>
  compiler_dalloca_windows window sc
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  drule calldata_memory_insts >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  `sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
   sb.cs_blocks = sa.cs_blocks` by
    (qpat_x_assum `compile_msg_data_to_memory _ = _` mp_tac >>
     simp[compile_msg_data_to_memory_def, compile_alloc_dynamic_def,
          emit_op_def, emit_void_def, comp_bind_def, comp_ignore_bind_def,
          comp_return_def, fresh_id_def, fresh_var_def, emit_def,
          emitted_insts_def, DROP_LENGTH_APPEND] >>
     strip_tac >> gvs[]) >>
  `sc.cs_blocks = sb.cs_blocks` by metis_tac[emit_op_same_blocks, same_blocks_def] >>
  `raw_call_dalloca_chunk (emitted_insts sa sb ++ emitted_insts sb sc) 1` by
    (simp[raw_call_dalloca_chunk_def] >>
     fs[mk_inst_def, fresh_var_distinct] >> metis_tac[]) >>
  `dalloca_windows window (emitted_insts sa sb ++ emitted_insts sb sc)` by
    (irule raw_call_dalloca_chunk_windows >> asm_rewrite_tac[]) >>
  `dalloca_windows window
      (sa.cs_current_insts ++ (emitted_insts sa sb ++ emitted_insts sb sc))` by
    (irule dalloca_windows_append >> fs[compiler_dalloca_windows_def]) >>
  gvs[compiler_dalloca_windows_def] >>
  full_simp_tac pure_ss [GSYM APPEND_ASSOC, APPEND] >> first_assum ACCEPT_TAC
QED

Theorem extract_context_dalloca_windows:
  extract_context_with_internals label internals st = SOME (ctx,data) /\
  compiler_dalloca_windows window st /\
  MEM fn ctx.ctx_functions /\ MEM bb fn.fn_blocks ==>
  dalloca_windows window bb.bb_instructions
Proof
  simp[extract_context_with_internals_def, compiler_dalloca_windows_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule package_internal_blocks_subset >> strip_tac >>
  gvs[mk_venom_context_def, mk_raw_function_def, order_abi_encode_blocks_mem,
      EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  `MEM bb st.cs_blocks \/
    bb = <|bb_label := st.cs_current_bb; bb_instructions := st.cs_current_insts|>`
      by metis_tac[MEM_APPEND, MEM_REVERSE, MEM] >>
  gvs[] >> metis_tac[]
QED

Definition create_copy_dalloca_chunk_def:
  create_copy_dalloca_chunk chunk k <=>
    k = 5 /\
    ?target value salt sa code a1 a2 shifted a3 preamble a4 size a5 alloc_ptr a6 a7
      code_dst a8 a9 buf a10 len sc created sd.
      emit_op EXTCODESIZE [target] sa = (code,a1) /\
      emit_void ASSERT [code] a1 = ((),a2) /\
      emit_op SHL [Lit 56w;code] a2 = (shifted,a3) /\
      emit_op OR [Lit 0x620000003d81600b3d39f3w;shifted] a3 =
        (preamble,a4) /\
      emit_op ADD [code;Lit 32w] a4 = (size,a5) /\
      compile_alloc_dynamic size a5 = (alloc_ptr,a6) /\
      emit_void MSTORE [alloc_ptr;preamble] a6 = ((),a7) /\
      emit_op ADD [alloc_ptr;Lit 32w] a7 = (code_dst,a8) /\
      emit_void EXTCODECOPY [target;code_dst;Lit 0w;code] a8 = ((),a9) /\
      emit_op ADD [alloc_ptr;Lit 21w] a9 = (buf,a10) /\
      emit_op ADD [code;Lit 11w] a10 = (len,sc) /\
      (case salt of NONE => emit_op CREATE [value;buf;len]
       | SOME salt_op => emit_op CREATE2 [value;buf;len;salt_op]) sc =
        (created,sd) /\
      chunk = emitted_insts sa sd
End

Theorem create_blueprint_dalloca_chunk_windows:
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  create_blueprint_dalloca_chunk chunk 1 ==>
  dalloca_windows window chunk
Proof
  rewrite_tac[dalloca_windows_def] >> rpt strip_tac >>
  `window chunk 1` by
    (qpat_assum `!c. create_blueprint_dalloca_chunk c 1 ==> window c 1`
       (qspec_then `chunk` mp_tac) >> simp[]) >>
  drule create_blueprint_dalloca_chunk_parts >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> DALLOCA) (middle ++ [effect])` by
    (simp[EVERY_APPEND] >> conj_tac
     >- (fs[EVERY_MEM] >> metis_tac[])
     >> fs[]) >>
  `j = 1` by
    (qpat_x_assum `EVERY (\i. i.inst_opcode <> DALLOCA) _`
       (assume_tac o PURE_REWRITE_RULE[EVERY_EL]) >>
     Cases_on `j` >> fs[] >> rename1 `n = 0` >>
     Cases_on `n` >> fs[] >>
     qpat_x_assum `!k:num. k < _ ==> _` drule >> simp[]) >>
  qexistsl_tac [`[]`, `chunk`, `[]`, `1`] >> simp[]
QED

Theorem create_blueprint_dalloca_chunk_to_window:
  create_blueprint_dalloca_chunk chunk k /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = prefix ++ chunk ++ suffix /\
  s.vs_inst_idx = LENGTH prefix + k /\
  i = EL s.vs_inst_idx bb.bb_instructions ==>
  create_blueprint_dalloca_window fn i s
Proof
  strip_tac >> drule create_blueprint_dalloca_chunk_parts >> strip_tac >>
  simp[create_blueprint_dalloca_window_def] >>
  qexistsl_tac [`prefix`, `chunk`, `suffix`] >> gvs[EL_APPEND_EQN]
QED

Theorem create_copy_dalloca_chunk_opcodes:
  create_copy_dalloca_chunk chunk k ==>
  k = 5 /\
  ?effect.
    MEM effect [CREATE;CREATE2] /\
    MAP (\i. i.inst_opcode) chunk =
      [EXTCODESIZE; ASSERT; SHL; OR; ADD; DALLOCA; MSTORE; ADD; EXTCODECOPY;
       ADD; ADD; effect]
Proof
  rw[create_copy_dalloca_chunk_def] >>
  Cases_on `salt` >>
  gvs[compile_alloc_dynamic_def, emit_op_def, emit_void_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def] >>
  PURE_REWRITE_TAC [emitted_insts_def, GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
  simp[mk_inst_def, DROP_LENGTH_APPEND] >> metis_tac[]
QED

Theorem create_copy_dalloca_chunk_windows:
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  create_copy_dalloca_chunk chunk 5 ==>
  dalloca_windows window chunk
Proof
  rewrite_tac[dalloca_windows_def] >> strip_tac >> gen_tac >> strip_tac >>
  drule create_copy_dalloca_chunk_opcodes >> strip_tac >>
  `LENGTH chunk = 12` by
    (qpat_assum `MAP _ chunk = _`
       (mp_tac o AP_TERM ``LENGTH: opcode list -> num``) >> simp[]) >>
  `EL j (MAP (\i. i.inst_opcode) chunk) = DALLOCA` by simp[EL_MAP] >>
  `j = 5` by
    (`j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/
      j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/ j = 11` by decide_tac >>
     gvs[]) >>
  qexistsl_tac [`[]`, `chunk`, `[]`, `5`] >> simp[]
QED

Definition create_copy_dalloca_window_def:
  create_copy_dalloca_window fn i s <=>
    ?bb prefix chunk suffix.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      bb.bb_instructions = prefix ++ chunk ++ suffix /\
      s.vs_inst_idx = LENGTH prefix + 5 /\
      i = EL 5 chunk /\
      create_copy_dalloca_chunk chunk 5
End

Theorem create_copy_dalloca_chunk_to_window:
  create_copy_dalloca_chunk chunk k /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = prefix ++ chunk ++ suffix /\
  s.vs_inst_idx = LENGTH prefix + k /\
  i = EL s.vs_inst_idx bb.bb_instructions ==>
  create_copy_dalloca_window fn i s
Proof
  strip_tac >> drule create_copy_dalloca_chunk_opcodes >> strip_tac >>
  `LENGTH chunk = 12` by
    (qpat_assum `MAP _ chunk = _`
       (mp_tac o AP_TERM ``LENGTH: opcode list -> num``) >> simp[]) >>
  simp[create_copy_dalloca_window_def] >>
  qexistsl_tac [`prefix`, `chunk`, `suffix`] >>
  gvs[EL_APPEND_EQN]
QED

Theorem create_copy_dalloca_chunk_parts:
  create_copy_dalloca_chunk chunk 5 ==>
  ?prologue alloc middle effect.
    chunk = prologue ++ alloc :: middle ++ [effect] /\
    LENGTH prologue = 5 /\ LENGTH middle = 5 /\
    alloc.inst_opcode = DALLOCA /\
    MEM effect.inst_opcode [CREATE; CREATE2] /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI /\
               i.inst_opcode <> INVOKE) prologue /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
               ~MEM i.inst_opcode [DALLOCA; CALL; STATICCALL; DELEGATECALL;
                                   CREATE; CREATE2]) middle
Proof
  strip_tac >>
  qexistsl_tac [`TAKE 5 chunk`, `EL 5 chunk`, `TAKE 5 (DROP 6 chunk)`,
                `EL 11 chunk`] >>
  gvs[create_copy_dalloca_chunk_def] >> Cases_on `salt` >>
  gvs[compile_alloc_dynamic_def, emit_op_def, emit_void_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def] >>
  SIMP_TAC pure_ss [emitted_insts_def, GSYM APPEND_ASSOC, APPEND, DROP_LENGTH_APPEND] >>
  simp[DROP_LENGTH_APPEND, mk_inst_def, is_terminator_def]
QED

Theorem create_copy_dalloca_chunk_size:
  create_copy_dalloca_chunk chunk 5 /\
  account_code_lengths_ok s.vs_accounts /\
  run_inst_seq (TAKE 5 chunk) s = OK t ==>
  ?op sz. (EL 5 chunk).inst_operands = [op] /\
           eval_operand op t = SOME sz /\ w2n sz < 2 ** 64
Proof
  strip_tac >> fs[create_copy_dalloca_chunk_def] >>
  `TAKE 5 chunk = emitted_insts sa a5 /\
   (EL 5 chunk).inst_operands = [size'] /\
   ?hd tl. TAKE 5 chunk = hd :: tl /\
          hd.inst_opcode = EXTCODESIZE /\ hd.inst_operands = [target]` by
    (Cases_on `salt` >>
     gvs[compile_alloc_dynamic_def, emit_op_def, emit_void_def,
         comp_bind_def, comp_ignore_bind_def, comp_return_def,
         fresh_id_def, fresh_var_def, emit_def] >>
     SIMP_TAC pure_ss [emitted_insts_def, GSYM APPEND_ASSOC, APPEND, DROP_LENGTH_APPEND] >>
     simp[mk_inst_def, DROP_LENGTH_APPEND]) >>
  `?addr. eval_operand target s = SOME addr` by
    (qpat_x_assum `run_inst_seq _ _ = _` mp_tac >>
     simp[run_inst_seq_def, step_inst_base_opcode_eqs, exec_read1_def,
          AllCaseEqs()] >> metis_tac[]) >>
  qexists_tac `size'` >> simp[] >>
  `LENGTH (lookup_account (w2w addr) s.vs_accounts).code <= 24576` by
    fs[account_code_lengths_ok_def] >>
  `run_inst_seq (emitted_insts sa a5) s = OK t` by metis_tac[] >>
  mp_tac (Q.SPECL [`target`, `sa`, `code`, `a1`, `a2`, `shifted`,
    `a3`, `preamble`, `a4`, `size'`, `a5`, `s`, `addr`, `t`] create_copy_prefix) >>
  simp[] >> metis_tac[]
QED

Theorem create_copy_dalloca_chunk_geometry:
  create_copy_dalloca_chunk chunk 5 /\
  run_inst_seq [EL 4 chunk] seed = OK pre /\
  run_inst_seq (TAKE 6 (DROP 5 chunk)) pre = OK ready /\
  eval_operands (EL 11 chunk).inst_operands ready = SOME ws /\
  (EL 5 chunk).inst_operands = [op] /\ eval_operand op pre = SOME sz ==>
  ?value len salt.
    (((EL 11 chunk).inst_opcode = CREATE /\
       ws = [value; pre.vs_fmp + 21w; len]) \/
     ((EL 11 chunk).inst_opcode = CREATE2 /\
       ws = [value; pre.vs_fmp + 21w; len; salt])) /\
    sz = len + 21w
Proof
  strip_tac >> fs[create_copy_dalloca_chunk_def] >>
  `[EL 4 chunk] = emitted_insts a4 a5 /\
   TAKE 6 (DROP 5 chunk) = emitted_insts a5 sc /\
   (EL 5 chunk).inst_operands = [size'] /\
   ((EL 11 chunk).inst_opcode = CREATE /\
     (EL 11 chunk).inst_operands = [value;buf;len]) \/
   ([EL 4 chunk] = emitted_insts a4 a5 /\
    TAKE 6 (DROP 5 chunk) = emitted_insts a5 sc /\
    (EL 5 chunk).inst_operands = [size'] /\
    (EL 11 chunk).inst_opcode = CREATE2 /\
    ?salt_op. (EL 11 chunk).inst_operands = [value;buf;len;salt_op])` by
    (Cases_on `salt` >>
     gvs[compile_alloc_dynamic_def, emit_op_def, emit_void_def,
         comp_bind_def, comp_ignore_bind_def, comp_return_def,
         fresh_id_def, fresh_var_def, emit_def] >>
     full_simp_tac pure_ss [emitted_insts_def, GSYM APPEND_ASSOC, APPEND, DROP_LENGTH_APPEND] >>
     gvs[mk_inst_def, DROP_APPEND, DROP_LENGTH_TOO_LONG]) >>
  `run_inst_seq (emitted_insts a4 a5) seed = OK pre /\
   run_inst_seq (emitted_insts a5 sc) pre = OK ready` by metis_tac[] >>
  mp_tac (Q.SPECL [`target`, `sa`, `code`, `a1`, `a2`, `shifted`,
    `a3`, `preamble`, `a4`, `size'`, `a5`, `alloc_ptr`, `a6`, `a7`,
    `code_dst`, `a8`, `a9`, `buf`, `a10`, `len`, `sc`, `seed`,
    `pre`, `ready`] create_copy_allocation_geometry) >>
  gvs[eval_operands_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem compile_create_copy_dalloca_chunk:
  compile_create_copy target value salt rof sa = (result,sb) ==>
  ?sd created chunk.
    create_copy_dalloca_chunk chunk 5 /\
    sd.cs_blocks = sa.cs_blocks /\
    sd.cs_current_bb = sa.cs_current_bb /\
    sd.cs_current_insts = sa.cs_current_insts ++ chunk /\
    compile_check_create_result created rof sd = (result,sb)
Proof
  strip_tac >> drule create_copy_create_prefix >> strip_tac >>
  qexistsl_tac [`sd`, `created`, `emitted_insts sa sd`] >>
  conj_tac
  >- (rewrite_tac[create_copy_dalloca_chunk_def] >> simp[] >>
      qexistsl_tac [`target`,`value`,`salt`,`sa`,`code`,`a1`,`a2`,`shifted`,
        `a3`,`preamble`,`a4`,`size'`,`a5`,`alloc_ptr`,`a6`,`a7`,`code_dst`,
        `a8`,`a9`,`buf`,`a10`,`len`,`sc`,`created`,`sd`] >>
      asm_rewrite_tac[]) >>
  Cases_on `salt` >>
  gvs[compile_alloc_dynamic_def, emit_op_def, emit_void_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def] >>
  PURE_REWRITE_TAC [emitted_insts_def, GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
  simp[DROP_LENGTH_APPEND]
QED

Theorem dalloca_windows_bind_result:
  preserves_dalloca_windows window m /\ (!st. P (FST (m st))) /\
  (!x. P x ==> preserves_dalloca_windows window (f x)) ==>
  preserves_dalloca_windows window (comp_bind m f)
Proof
  rw[preserves_dalloca_windows_def, comp_bind_def] >>
  pairarg_tac >> gvs[] >> metis_tac[pairTheory.FST]
QED

Theorem dalloca_windows_ignore_bind:
  preserves_dalloca_windows window m /\ preserves_dalloca_windows window n ==>
  preserves_dalloca_windows window (comp_ignore_bind m n)
Proof
  strip_tac >> rewrite_tac[comp_ignore_bind_def] >> irule dalloca_windows_bind >> simp[]
QED

Theorem dalloca_windows_emit_helpers:
  opc <> DALLOCA ==>
  preserves_dalloca_windows window (emit_op opc ops) /\
  preserves_dalloca_windows window (emit_void opc ops) /\
  preserves_dalloca_windows window (emit_inst opc ops outs)
Proof
  strip_tac >> simp[emit_op_def, emit_void_def, emit_inst_def] >>
  rpt conj_tac >>
  rpt (FIRST [
    CHANGED_TAC (simp[dalloca_windows_fresh, dalloca_windows_return,
      dalloca_windows_emit, mk_inst_def]),
    gen_tac, irule dalloca_windows_bind >> conj_tac,
    irule dalloca_windows_ignore_bind >> conj_tac])
QED

Theorem dalloca_windows_alloc_buffer:
  preserves_dalloca_windows window (compile_alloc_buffer nbytes)
Proof
  simp[compile_alloc_buffer_def] >> irule dalloca_windows_bind >>
  simp[dalloca_windows_emit_helpers, dalloca_windows_return]
QED

Theorem dalloca_windows_select:
  preserves_dalloca_windows window (compile_select c a b)
Proof
  simp[compile_select_def] >>
  rpt (FIRST [
    CHANGED_TAC (simp[dalloca_windows_emit_helpers]),
    gen_tac, irule dalloca_windows_bind >> conj_tac])
QED

fun windows_tac thms =
  rpt (FIRST [
    CHANGED_TAC (simp(thms @ [LET_THM, pairTheory.FORALL_PROD, pairTheory.UNCURRY_DEF,
      dalloca_windows_emit_helpers, dalloca_windows_new_block,
      dalloca_windows_fresh, dalloca_windows_return, dalloca_windows_select,
      dalloca_windows_alloc_buffer])),
    gen_tac, irule dalloca_windows_bind >> conj_tac,
    irule dalloca_windows_ignore_bind >> conj_tac,
    COND_CASES_TAC, BasicProvers.TOP_CASE_TAC]);

val windows_pure_tac = windows_tac [];

Theorem dalloca_windows_raw_call_outbuf:
  preserves_dalloca_windows window (compile_raw_call_outbuf max_outsize)
Proof
  rewrite_tac[compile_raw_call_outbuf_def] >> windows_pure_tac
QED

Theorem dalloca_windows_raw_call_finish:
  preserves_dalloca_windows window
    (compile_raw_call_finish addr dp dl gas value ty n rev out dest)
Proof
  Cases_on `ty` >> simp[compile_raw_call_finish_def] >> windows_pure_tac
QED

Theorem dalloca_windows_msg_data_followed_by_call:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  preserves_dalloca_windows window
    (comp_bind compile_msg_data_to_memory
      (\(ptr,len). compile_raw_call_finish addr ptr len gas value ty n rev out dest))
Proof
  strip_tac >> Cases_on `ty` >>
  simp[preserves_dalloca_windows_def, Once comp_bind_def] >>
  rpt gen_tac >> pairarg_tac >> simp[] >> strip_tac >>
  Cases_on `a` >> gvs[] >>
  qpat_x_assum `compile_raw_call_finish _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_raw_call_finish_def] >>
  once_rewrite_tac[comp_bind_def] >> simp[LET_THM] >>
  pairarg_tac >> simp[] >> strip_tac >>
  rename1 `emit_op _ _ _ = (success,after_call)` >>
  `compiler_dalloca_windows window after_call` by
    (irule compile_raw_call_dalloca_chunk >> rpt (goal_assum drule) >>
     simp[] >> metis_tac[]) >>
  qmatch_asmsub_abbrev_tac `tail after_call = _` >>
  `preserves_dalloca_windows window tail` by
    (qunabbrev_tac `tail` >> rpt (pop_assum kall_tac) >> windows_pure_tac) >>
  metis_tac[preserves_dalloca_windows_def]
QED

Theorem dalloca_windows_check_create_result[local]:
  preserves_dalloca_windows window (compile_check_create_result result rev)
Proof
  rewrite_tac[compile_check_create_result_def] >> windows_pure_tac
QED

Theorem dalloca_windows_create_copy:
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) ==>
  preserves_dalloca_windows window (compile_create_copy target value salt rev)
Proof
  rw[preserves_dalloca_windows_def] >>
  drule compile_create_copy_dalloca_chunk >> strip_tac >>
  `dalloca_windows window chunk` by metis_tac[create_copy_dalloca_chunk_windows] >>
  `compiler_dalloca_windows window sd` by
    gvs[compiler_dalloca_windows_def, dalloca_windows_append] >>
  metis_tac[dalloca_windows_check_create_result, preserves_dalloca_windows_def]
QED

Theorem dalloca_windows_create_blueprint_append:
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  preserves_dalloca_windows window
    (compile_create_blueprint_append target value salt offset code args_ptr args_len rev)
Proof
  rw[preserves_dalloca_windows_def] >>
  drule compile_create_blueprint_dalloca_chunk >> strip_tac >>
  `dalloca_windows window chunk` by metis_tac[create_blueprint_dalloca_chunk_windows] >>
  `compiler_dalloca_windows window sd` by
    gvs[compiler_dalloca_windows_def, dalloca_windows_append] >>
  metis_tac[dalloca_windows_check_create_result, preserves_dalloca_windows_def]
QED

Theorem extend_restore_excludes_effect[local]:
  extend_restore_ok bbs b0 a mids bk r /\
  a < j /\ j < LENGTH b0.bb_instructions /\
  MEM (EL j b0.bb_instructions).inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  (!k. a < k /\ k <= j ==> (EL k b0.bb_instructions).inst_opcode <> SETFMP) ==>
  F
Proof
  strip_tac >>
  qpat_x_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM]) >>
  `j - SUC a < LENGTH (DROP (SUC a) b0.bb_instructions) /\
   j - SUC a + SUC a = j` by (simp[] >> decide_tac) >>
  Cases_on `b0 = bk` >> FULL_SIMP_TAC bool_ss [EVERY_APPEND]
  >- (`j < r` by (CCONTR_TAC >> fs[] >> metis_tac[NOT_LESS]) >>
      qpat_x_assum `EVERY (\i. ~MEM _ i.inst_outputs /\ _) (TAKE _ _)`
        (mp_tac o REWRITE_RULE [EVERY_EL]) >>
      disch_then (qspec_then `j - SUC a` mp_tac) >>
      fs[EL_TAKE, EL_DROP] >> metis_tac[]) >>
  qpat_x_assum `EVERY (\i. ~MEM _ i.inst_outputs /\ _) (DROP _ _)`
    (mp_tac o REWRITE_RULE [EVERY_EL]) >>
  disch_then (qspec_then `j - SUC a` mp_tac) >>
  fs[EL_DROP] >> metis_tac[]
QED

Theorem strict_chunks_exclude_restores:
  function_dalloca_windows
    (\chunk k. raw_call_dalloca_chunk chunk k \/ create_copy_dalloca_chunk chunk k) fn /\
  (!bb. MEM bb fn.fn_blocks ==>
    dalloca_windows (\chunk k. raw_call_dalloca_chunk chunk k \/
      create_copy_dalloca_chunk chunk k) bb.bb_instructions) /\
  MEM i (fn_insts fn) ==> i.inst_opcode <> SETFMP
Proof
  strip_tac >> strip_tac >>
  drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
  qpat_x_assum `MEM i bb.bb_instructions`
    (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum `function_dalloca_windows _ _`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [function_dalloca_windows_def]) >>
  disch_then (qspecl_then [`bb`, `n`] mp_tac) >>
  impl_tac >- fs[] >> strip_tac >>
  `MEM b0 fn.fn_blocks /\ a < LENGTH b0.bb_instructions /\
   (EL a b0.bb_instructions).inst_opcode = DALLOCA` by
    (fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def] >> metis_tac[]) >>
  qpat_x_assum `!bb. _ ==> dalloca_windows _ _`
    (drule_then (mp_tac o BETA_RULE o Q.SPEC `a` o REWRITE_RULE [dalloca_windows_def])) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choosel_then [`prefix`, `chunk`, `suffix`, `k`]
    (MAP_EVERY ASSUME_TAC o CONJUNCTS)) >>
  `?m. k < m /\ m < LENGTH chunk /\
      MEM (EL m chunk).inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
      !l. k < l /\ l <= m ==> (EL l chunk).inst_opcode <> SETFMP` by
    (Cases_on `raw_call_dalloca_chunk chunk k`
     >- (gvs[raw_call_dalloca_chunk_def] >> qexists_tac `3` >>
         simp[mk_inst_def] >> rpt strip_tac >>
         `l = 2 \/ l = 3` by decide_tac >> gvs[mk_inst_def]) >>
     `create_copy_dalloca_chunk chunk k` by metis_tac[] >>
     drule create_copy_dalloca_chunk_opcodes >> strip_tac >>
     `LENGTH chunk = 12` by
       (qpat_assum `MAP _ chunk = _`
          (mp_tac o AP_TERM ``LENGTH:opcode list -> num``) >> simp[]) >>
     qexists_tac `11` >> simp[] >>
     `!l. l < 12 ==> (EL l chunk).inst_opcode = EL l (MAP (\i. i.inst_opcode) chunk)` by
       simp[EL_MAP] >>
     conj_tac >- fs[] >> rpt strip_tac >>
     `l = 6 \/ l = 7 \/ l = 8 \/ l = 9 \/ l = 10 \/ l = 11` by decide_tac >>
     gvs[]) >>
  mp_tac (Q.INST [`bbs` |-> `fn.fn_blocks`, `bk` |-> `bb`, `r` |-> `n`,
    `j` |-> `LENGTH (prefix:instruction list) + m`] extend_restore_excludes_effect) >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt conj_tac
     >- decide_tac
     >- (simp[] >> decide_tac)
     >- (fs[EL_APPEND_EQN] >> metis_tac[]) >>
     qx_gen_tac `j` >> strip_tac >>
     `LENGTH prefix <= j /\ j < LENGTH prefix + LENGTH chunk /\
      k < j - LENGTH prefix /\ j - LENGTH prefix <= m` by decide_tac >>
     simp[EL_APPEND_EQN] >> metis_tac[]) >>
  simp[]
QED

Theorem active_inst_dalloca_regions:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\ i.inst_opcode = DALLOCA /\
  function_dalloca_windows (\chunk k. raw_call_dalloca_chunk chunk k \/
    create_copy_dalloca_chunk chunk k \/ create_blueprint_dalloca_chunk chunk k) fn ==>
  raw_call_dalloca_window fn i s \/ create_copy_dalloca_window fn i s \/
  create_blueprint_dalloca_window fn i s \/ extend_dalloca_window fn i s
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   i = EL s.vs_inst_idx bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  qpat_x_assum `function_dalloca_windows _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [function_dalloca_windows_def]) >>
  first_x_assum (qspecl_then [`bb`, `s.vs_inst_idx`] mp_tac) >>
  (impl_tac >- fs[]) >>
  simp[dalloca_region_at_def] >> strip_tac >>
  metis_tac[raw_call_dalloca_chunk_to_window, create_copy_dalloca_chunk_to_window,
            create_blueprint_dalloca_chunk_to_window, ADD_COMM,
            loweringCallBudgetHistoryTheory.extend_dalloca_window_def]
QED

Theorem active_inst_dalloca_windows_with_blueprint:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\ i.inst_opcode = DALLOCA /\
  (!bb. MEM bb fn.fn_blocks ==>
    dalloca_windows (\chunk k. raw_call_dalloca_chunk chunk k \/
       create_copy_dalloca_chunk chunk k \/ create_blueprint_dalloca_chunk chunk k)
      bb.bb_instructions) ==>
  raw_call_dalloca_window fn i s \/ create_copy_dalloca_window fn i s \/
  create_blueprint_dalloca_window fn i s
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   i = EL s.vs_inst_idx bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  qpat_x_assum `!bb. MEM bb fn.fn_blocks ==> _` drule >> simp[dalloca_windows_def] >>
  disch_then (qspec_then `s.vs_inst_idx` mp_tac) >>
  fs[] >> strip_tac >>
  metis_tac[raw_call_dalloca_chunk_to_window, create_copy_dalloca_chunk_to_window,
            create_blueprint_dalloca_chunk_to_window, ADD_COMM]
QED

Theorem active_inst_dalloca_windows:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\ i.inst_opcode = DALLOCA /\
  (!bb. MEM bb fn.fn_blocks ==>
    dalloca_windows (\chunk k. raw_call_dalloca_chunk chunk k \/
                              create_copy_dalloca_chunk chunk k) bb.bb_instructions) ==>
  raw_call_dalloca_window fn i s \/ create_copy_dalloca_window fn i s
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   i = EL s.vs_inst_idx bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  qpat_x_assum `!bb. MEM bb fn.fn_blocks ==> _` drule >> simp[dalloca_windows_def] >>
  disch_then (qspec_then `s.vs_inst_idx` mp_tac) >>
  fs[] >> strip_tac >>
  metis_tac[raw_call_dalloca_chunk_to_window, create_copy_dalloca_chunk_to_window, ADD_COMM]
QED

(* Statement-facing steps track only branch destinations.  The stronger
   copy-side certificates are still sufficient, but not necessary here. *)
Definition peak_target_emit_step_def:
  peak_target_emit_step allowed st st' <=>
    cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
    compile_state_ok st' /\
    EVERY (\lbl. lbl IN allowed UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st') /\
    EVERY (\i. EVERY (\lbl. lbl IN allowed UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (extend_window_targets i))
      (added_insts st st')
End

Definition peak_target_region_step_def:
  peak_target_region_step window allowed binds st st' <=>
    peak_target_emit_step allowed st st' /\
    EVERY (\lbl. lbl IN binds UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st') /\
    ((EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
        (extend_window_targets i)) (state_insts st) /\
      (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future st.cs_next_label)) ==>
     (!bb j. peak_new_position st st' bb j /\
         (EL j bb.bb_instructions).inst_opcode = DALLOCA ==>
       peak_local_window window bb j \/
       (?mids bk r. peak_restore_region st st' bb j mids bk r)) /\
     (!bk r. peak_new_position st st' bk r /\
         (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
       ?b0 a mids. peak_restore_region st st' b0 a mids bk r /\
                   peak_new_position st st' b0 a))
End

Theorem peak_extend_window_targets_mk_inst:
  (!id ops outs. extend_window_targets (mk_inst id JMP ops outs) =
    MAP THE (FILTER IS_SOME (MAP get_label ops))) /\
  (!id ops outs. extend_window_targets (mk_inst id JNZ ops outs) =
    MAP THE (FILTER IS_SOME (MAP get_label (DROP 1 ops)))) /\
  (!id ops outs. extend_window_targets (mk_inst id DJMP ops outs) =
    MAP THE (FILTER IS_SOME (MAP get_label (DROP 1 ops)))) /\
  (!id opc ops outs. opc <> JMP /\ opc <> JNZ /\ opc <> DJMP ==>
    extend_window_targets (mk_inst id opc ops outs) = []) /\
  (!id t outs. extend_window_targets (mk_inst id JMP [Label t] outs) = [t]) /\
  (!id cond t f outs.
    extend_window_targets (mk_inst id JNZ [cond; Label t; Label f] outs) = [t;f]) /\
  (!id sel ts outs.
    extend_window_targets (mk_inst id DJMP (sel::MAP Label ts) outs) = ts)
Proof
  simp[loweringCallBudgetHistoryTheory.extend_window_targets_def, get_successors_def,
       mk_inst_def, is_terminator_def, venomStateTheory.get_label_def] >>
  conj_tac >- (Cases_on `opc` >> simp[]) >>
  Induct_on `ts` >> simp[venomStateTheory.get_label_def]
QED

Theorem peak_target_emit_from_strong[local]:
  peak_emit_step allowed a b ==> peak_target_emit_step allowed a b
Proof
  rw[peak_emit_step_def, peak_target_emit_step_def] >>
  irule peak_window_targets_every >> simp[]
QED

Theorem peak_target_region_step_from_open:
  peak_open_region_step window allowed binds a b ==>
  peak_target_region_step window allowed binds a b
Proof
  simp[peak_open_region_step_def, peak_target_region_step_def] >>
  metis_tac[peak_target_emit_from_strong]
QED

Theorem peak_target_emit_compose[local]:
  peak_target_emit_step allowed a b /\ peak_target_emit_step allowed b c ==>
  peak_target_emit_step allowed a c
Proof
  simp[peak_target_emit_step_def] >> strip_tac >>
  drule_all compilerInstructionSuffixTheory.added_insts_append >> disch_then SUBST1_TAC >>
  drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `a.cs_next_label <= c.cs_next_label` by decide_tac >>
  drule_all peak_emit_slice_subsets >>
  disch_then (qspec_then `allowed` strip_assume_tac) >>
  simp[EVERY_APPEND] >>
  fs[SUBSET_DEF, EVERY_MEM] >> metis_tac[]
QED

Theorem peak_target_emit_mono[local]:
  allowed SUBSET more /\ peak_target_emit_step allowed a b ==>
  peak_target_emit_step more a b
Proof
  simp[peak_target_emit_step_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_target_emit_discharge[local]:
  extra SUBSET (compiler_labels_future a.cs_next_label DIFF
                 compiler_labels_future b.cs_next_label) /\
  peak_target_emit_step (allowed UNION extra) a b ==> peak_target_emit_step allowed a b
Proof
  simp[peak_target_emit_step_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_target_emit_capture[local]:
  peak_target_emit_step allowed a b /\
  extra SUBSET (compiler_labels_future a.cs_next_label DIFF
                 compiler_labels_future b.cs_next_label) /\
  peak_target_emit_step (allowed UNION extra) b c ==>
  peak_target_emit_step allowed a c
Proof
  strip_tac >> irule peak_target_emit_discharge >> qexists_tac `extra` >>
  conj_tac
  >- (gvs[peak_target_emit_step_def, SUBSET_DEF] >>
      metis_tac[compiler_labels_future_antimono, SUBSET_DEF]) >>
  irule peak_target_emit_compose >> qexists_tac `b` >> simp[] >>
  irule peak_target_emit_mono >> qexists_tac `allowed` >> simp[SUBSET_DEF]
QED

Theorem peak_target_emit_fresh_label_scope[local]:
  compile_state_ok st /\ fresh_label suffix st = (lbl,st') /\
  peak_target_emit_step (lbl INSERT allowed) st' st'' ==>
  peak_target_emit_step allowed st st''
Proof
  strip_tac >> drule_all peak_emit_step_fresh_label >> strip_tac >>
  `allowed UNION {lbl} = lbl INSERT allowed` by (simp[EXTENSION] >> metis_tac[]) >>
  irule peak_target_emit_capture >> qexistsl_tac [`st'`, `{lbl}`] >>
  simp[] >> metis_tac[peak_target_emit_from_strong]
QED

Theorem peak_target_emit_bind[local]:
  peak_target_emit_step allowed st (SND (m st)) /\
  (!x s. compile_state_ok s ==> peak_target_emit_step allowed s (SND (f x s))) ==>
  peak_target_emit_step allowed st (SND (comp_bind m f st))
Proof
  Cases_on `m st` >> simp[comp_bind_def] >> strip_tac >>
  irule peak_target_emit_compose >> goal_assum drule >>
  first_x_assum irule >> fs[peak_target_emit_step_def]
QED

Theorem peak_target_emit_ignore_bind[local]:
  peak_target_emit_step allowed st (SND (m st)) /\
  (!s. compile_state_ok s ==> peak_target_emit_step allowed s (SND (n s))) ==>
  peak_target_emit_step allowed st (SND (comp_ignore_bind m n st))
Proof
  simp[comp_ignore_bind_def, peak_target_emit_bind]
QED

Theorem peak_target_emit_deltas[local]:
  added_labels st (SND (emit i st)) = [] /\
  added_insts st (SND (emit i st)) = [i]
Proof
  conj_tac
  >- (irule peak_added_labels_from_stream >> simp[all_blocks_def, emit_def, MAP_APPEND]) >>
  `state_insts (SND (emit i st)) = state_insts st ++ [i]` by
    simp[state_insts_def, all_blocks_def, emit_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  simp[added_insts_def, DROP_LENGTH_APPEND]
QED

Theorem peak_target_emit_emit[local]:
  compile_state_ok st /\ EVERY (\lbl. lbl IN allowed) (extend_window_targets i) ==>
  peak_target_emit_step allowed st (SND (emit i st))
Proof
  strip_tac >> simp[peak_target_emit_step_def, peak_target_emit_deltas, emit_def,
                   cs_extends_same_block, compile_state_ok_def, bound_labels_def] >>
  fs[compile_state_ok_def, bound_labels_def]
QED

Theorem peak_target_mk_inst_same_ops[local]:
  extend_window_targets (mk_inst id opc ops outs) =
  extend_window_targets (mk_inst 0 opc ops [])
Proof
  Cases_on `opc` >> simp[peak_extend_window_targets_mk_inst]
QED

Theorem peak_target_emit_helpers[local]:
  compile_state_ok st /\
  EVERY (\lbl. lbl IN allowed) (extend_window_targets (mk_inst 0 opc ops [])) ==>
  peak_target_emit_step allowed st (SND (emit_op opc ops st)) /\
  peak_target_emit_step allowed st (SND (emit_void opc ops st)) /\
  peak_target_emit_step allowed st (SND (emit_inst opc ops outs st))
Proof
  strip_tac >> rewrite_tac[emit_op_def, emit_void_def, emit_inst_def] >>
  rpt (FIRST [
    conj_tac, gen_tac, disch_tac,
    irule peak_target_emit_bind, irule peak_target_emit_ignore_bind,
    CHANGED_TAC (simp[peak_emit_step_fresh_id, peak_emit_step_fresh_var,
                      peak_emit_step_return, peak_target_emit_from_strong]),
    irule peak_target_emit_emit >> simp[Once peak_target_mk_inst_same_ops]])
QED

Theorem peak_target_emit_step_rules:
  (peak_emit_step allowed a b ==> peak_target_emit_step allowed a b) /\
  (compile_state_ok a ==> peak_target_emit_step allowed a a) /\
  (peak_target_emit_step allowed a b /\ peak_target_emit_step allowed b c ==>
    peak_target_emit_step allowed a c) /\
  (allowed SUBSET more /\ peak_target_emit_step allowed a b ==>
    peak_target_emit_step more a b) /\
  (extra SUBSET (compiler_labels_future a.cs_next_label DIFF
                 compiler_labels_future b.cs_next_label) /\
   peak_target_emit_step (allowed UNION extra) a b ==> peak_target_emit_step allowed a b) /\
  (peak_target_emit_step allowed a b /\
   extra SUBSET (compiler_labels_future a.cs_next_label DIFF
                  compiler_labels_future b.cs_next_label) /\
   peak_target_emit_step (allowed UNION extra) b c ==> peak_target_emit_step allowed a c) /\
  (compile_state_ok st /\ fresh_label suffix st = (lbl,mid) /\
   peak_target_emit_step (lbl INSERT allowed) mid fin ==> peak_target_emit_step allowed st fin) /\
  (peak_target_emit_step allowed st (SND (m st)) /\
   (!x s. compile_state_ok s ==> peak_target_emit_step allowed s (SND (f x s))) ==>
    peak_target_emit_step allowed st (SND (comp_bind m f st))) /\
  (peak_target_emit_step allowed st (SND (m st)) /\
   (!s. compile_state_ok s ==> peak_target_emit_step allowed s (SND (n s))) ==>
    peak_target_emit_step allowed st (SND (comp_ignore_bind m n st))) /\
  (compile_state_ok st ==> peak_target_emit_step allowed st (SND (comp_return x st))) /\
  (compile_state_ok st ==> peak_target_emit_step allowed st (SND (comp_get st))) /\
  (compile_state_ok st ==> peak_target_emit_step allowed st (SND (fresh_var st))) /\
  (compile_state_ok st ==> peak_target_emit_step allowed st (SND (fresh_id st))) /\
  (compile_state_ok st /\ fresh_label suffix st = (lbl,mid) ==>
    peak_target_emit_step allowed st mid /\ label_external mid lbl /\
    lbl IN compiler_labels_future st.cs_next_label DIFF
           compiler_labels_future mid.cs_next_label) /\
  (compile_state_ok st /\ label_external st lbl /\ lbl IN allowed /\
   new_block lbl st = (old,st') ==> peak_target_emit_step allowed st st') /\
  (compile_state_ok st /\ EVERY (\lbl. lbl IN allowed) (extend_window_targets i) ==>
    peak_target_emit_step allowed st (SND (emit i st))) /\
  (compile_state_ok st /\
   EVERY (\lbl. lbl IN allowed) (extend_window_targets (mk_inst 0 opc ops [])) ==>
    peak_target_emit_step allowed st (SND (emit_op opc ops st)) /\
    peak_target_emit_step allowed st (SND (emit_void opc ops st)) /\
    peak_target_emit_step allowed st (SND (emit_inst opc ops outs st)))
Proof
  conj_tac >- MATCH_ACCEPT_TAC peak_target_emit_from_strong >>
  conj_tac >- metis_tac[peak_emit_step_refl, peak_target_emit_from_strong] >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_emit_compose >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_emit_mono >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_emit_discharge >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_emit_capture >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_emit_fresh_label_scope >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_emit_bind >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_emit_ignore_bind >>
  conj_tac >- metis_tac[peak_emit_step_return, peak_target_emit_from_strong] >>
  conj_tac >- (simp[comp_get_def] >> metis_tac[peak_emit_step_refl, peak_target_emit_from_strong]) >>
  conj_tac >- metis_tac[peak_emit_step_fresh_var, peak_target_emit_from_strong] >>
  conj_tac >- metis_tac[peak_emit_step_fresh_id, peak_target_emit_from_strong] >>
  conj_tac >- metis_tac[peak_emit_step_fresh_label, peak_target_emit_from_strong] >>
  conj_tac >- metis_tac[peak_emit_step_new_block, peak_target_emit_from_strong] >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_emit_emit >>
  MATCH_ACCEPT_TAC peak_target_emit_helpers
QED

Theorem peak_target_guard[local]:
  peak_target_emit_step allowed a b /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
        (extend_window_targets i)) (state_insts a) /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) ==>
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future b.cs_next_label)
        (extend_window_targets i)) (state_insts b) /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future b.cs_next_label)
Proof
  strip_tac >> fs[peak_target_emit_step_def] >>
  drule state_insts_cs_extends >> disch_then SUBST1_TAC >>
  drule compiler_labels_future_antimono >>
  simp[EVERY_MEM, SUBSET_DEF] >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_extend_restore_target_append[local]:
  extend_restore_ok (all_blocks b) b0 a mids bk r /\ b0 <> bk /\
  EVERY (\bb. MEM bb b.cs_blocks) (b0::mids) /\ cs_extends b c /\ compile_state_ok b /\
  MEM bk' (all_blocks c) /\ bk'.bb_label = bk.bb_label /\
  bk'.bb_instructions = bk.bb_instructions ++ ext /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN bk.bb_label INSERT set (MAP (\bb. bb.bb_label) mids))
                  (extend_window_targets i)) (added_insts b c) ==>
  extend_restore_ok (all_blocks c) b0 a mids bk' r
Proof
  strip_tac >>
  `EVERY (\bb. MEM bb (all_blocks c)) (b0::mids)` by
    (fs[EVERY_MEM] >> metis_tac[peak_finished_blocks_extend, peak_finished_block_in_stream]) >>
  `!bb. MEM bb (all_blocks b) /\ ~MEM bb (b0::mids) ==>
    EVERY (\i. EVERY (\lbl. lbl NOTIN bk.bb_label INSERT set (MAP (\bb. bb.bb_label) mids))
                  (extend_window_targets i)) bb.bb_instructions` by
    fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM] >>
  `~MEM <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>
        (b0::mids)` by
    (CCONTR_TAC >>
     `MEM <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>
        b.cs_blocks` by (fs[EVERY_MEM] >> metis_tac[]) >>
     fs[compile_state_ok_def, MEM_MAP] >>
     qpat_x_assum `!bb. b.cs_current_bb = bb.bb_label ==> _`
       (qspec_then `<|bb_label := b.cs_current_bb;
                     bb_instructions := b.cs_current_insts|>` mp_tac) >> simp[]) >>
  `!bb. MEM bb (all_blocks c) /\ ~MEM bb (b0::mids) ==>
    EVERY (\i. EVERY (\lbl. lbl NOTIN bk.bb_label INSERT set (MAP (\bb. bb.bb_label) mids))
                  (extend_window_targets i)) bb.bb_instructions` by
    (rpt strip_tac >> irule peak_every_block_transport >>
     qexistsl_tac [`b`, `c`, `b0::mids`] >> simp[]) >>
  `b0.bb_label <> bk.bb_label` by fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM] >>
  `b0 <> bk'` by metis_tac[] >>
  `~MEM (HD (all_blocks c)) (bk'::mids)` by
    (drule peak_head_block_label >> strip_tac >>
     `!x. MEM x (bk::mids) ==> MEM x (all_blocks b)` by
       (fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM, EVERY_MEM] >>
        metis_tac[]) >>
     `MEM (HD (all_blocks b)) (all_blocks b)` by
       (Cases_on `all_blocks b` >> fs[all_blocks_def]) >>
     `!x. MEM x (bk::mids) ==> (HD (all_blocks b)).bb_label <> x.bb_label` by
       (fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM] >>
        metis_tac[peak_blocks_same_label]) >>
     qpat_x_assum `!x. MEM x (bk::mids) ==> _` mp_tac >>
     simp[] >> strip_tac >> conj_tac >- (strip_tac >> gvs[]) >>
     strip_tac >> qpat_x_assum `!x. x = bk \/ MEM x mids ==> _`
       (qspec_then `HD (all_blocks c)` mp_tac) >> simp[]) >>
  fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM, EL_APPEND_EQN, TAKE_APPEND1] >>
  `r <= LENGTH bk.bb_instructions` by decide_tac >> simp[TAKE_APPEND1]
QED

Theorem peak_target_restore_avoid[local]:
  peak_target_emit_step allowed b c /\ compile_state_ok b /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  EVERY (\bb. bb.bb_label IN compiler_labels_future a.cs_next_label) targets /\
  EVERY (\bb. MEM bb (all_blocks b)) targets ==>
  EVERY (\i. EVERY (\lbl. lbl NOTIN set (MAP (\bb. bb.bb_label) targets))
                  (extend_window_targets i)) (added_insts b c)
Proof
  simp[peak_target_emit_step_def, EVERY_MEM, MEM_MAP] >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  CCONTR_TAC >> fs[] >>
  `bb.bb_label NOTIN compiler_labels_future b.cs_next_label` by
    metis_tac[peak_bound_block_not_future] >>
  metis_tac[]
QED

Theorem peak_target_restore_transport[local]:
  peak_restore_region a b b0 i mids bk j /\ compile_state_ok b /\
  peak_target_emit_step allowed b c /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) ==>
  ?b0' bk' p q.
    peak_restore_region a c b0' i mids bk' j /\
    MEM b0' (all_blocks c) /\ MEM bk' (all_blocks c) /\
    b0'.bb_label = b0.bb_label /\ bk'.bb_label = bk.bb_label /\
    b0'.bb_instructions = b0.bb_instructions ++ p /\
    bk'.bb_instructions = bk.bb_instructions ++ q
Proof
  strip_tac >> `cs_extends b c` by fs[peak_target_emit_step_def] >>
  `MEM b0 (all_blocks b) /\ MEM bk (all_blocks b) /\
   EVERY (\bb. MEM bb (all_blocks b)) mids` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  Cases_on `b0 = bk`
  >- (gvs[] >> drule_all peak_block_extension >> strip_tac >>
      qexistsl_tac [`new`, `new`, `ext`, `ext`] >> simp[peak_restore_region_def] >>
      irule peak_extend_restore_same_append >> metis_tac[peak_restore_region_def]) >>
  `MEM b0 b.cs_blocks /\ EVERY (\bb. MEM bb b.cs_blocks) mids /\
   bk.bb_label IN compiler_labels_future a.cs_next_label /\
   EVERY (\bb. bb.bb_label IN compiler_labels_future a.cs_next_label) mids` by
    fs[peak_restore_region_def] >>
  drule_all peak_block_extension >> strip_tac >>
  `MEM b0 (all_blocks c) /\ EVERY (\bb. MEM bb c.cs_blocks) (b0::mids)` by
    (fs[EVERY_MEM] >> metis_tac[peak_finished_blocks_extend, peak_finished_block_in_stream]) >>
  `EVERY (\i. EVERY (\lbl. lbl NOTIN set (MAP (\bb. bb.bb_label) (bk::mids)))
                  (extend_window_targets i)) (added_insts b c)` by
    (irule peak_target_restore_avoid >> simp[] >> qexistsl_tac [`a`, `allowed`] >> simp[]) >>
  qexistsl_tac [`b0`, `new`, `[]`, `ext`] >> simp[peak_restore_region_def] >>
  irule peak_extend_restore_target_append >> simp[] >>
  qexistsl_tac [`b`, `bk`, `ext`] >> fs[peak_restore_region_def]
QED

Theorem peak_target_restore_decode_transport:
  peak_restore_region a b b0 i mids bk j /\ compile_state_ok b /\ shape_base_state b /\
  func.fn_blocks = all_blocks b /\ next.fn_blocks = all_blocks c /\
  extend_decode_window_ok func b0 i mids bk j /\
  peak_target_emit_step allowed b c /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  (!v. not_fresh_at b v ==>
    pointer_derived_vars next {v} INTER {x | not_fresh_at b x} SUBSET
      pointer_derived_vars func {v}) ==>
  ?b0' bk'. peak_restore_region a c b0' i mids bk' j /\
    b0'.bb_label = b0.bb_label /\ bk'.bb_label = bk.bb_label /\
    extend_decode_window_ok next b0' i mids bk' j
Proof
  strip_tac >> drule_all peak_target_restore_transport >> strip_tac >>
  `compile_state_ok c /\ cs_extends b c` by fs[peak_target_emit_step_def] >>
  `extend_restore_ok func.fn_blocks b0 i mids bk j` by fs[peak_restore_region_def] >>
  `MEM b0 (all_blocks b) /\ MEM bk (all_blocks b) /\ i < LENGTH b0.bb_instructions` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  `(b0 = bk <=> b0' = bk') /\ (b0 <> bk ==> p = [])` by
    (conj_tac >- metis_tac[peak_blocks_same_label] >>
     strip_tac >>
     `MEM b0 b.cs_blocks` by fs[peak_restore_region_def] >>
     `MEM b0 (all_blocks c)` by metis_tac[peak_finished_blocks_extend, peak_finished_block_in_stream] >>
     `b0' = b0` by metis_tac[peak_blocks_same_label] >> fs[]) >>
  qexistsl_tac [`b0'`, `bk'`] >> simp[] >>
  irule extend_decode_window_append_blocks >>
  qexistsl_tac [`b0`, `bk`, `func`, `p`, `q`] >> simp[] >> rpt strip_tac >>
  `!bb inst. MEM bb (all_blocks b) /\ MEM inst bb.bb_instructions ==> MEM inst (state_insts b)` by
    (simp[state_insts_def, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  `not_fresh_at b v /\ not_fresh_at b x` by
    (fs[shape_base_state_def] >> metis_tac[EL_MEM, MEM]) >>
  `pointer_derived_vars next {v} INTER {y | not_fresh_at b y} SUBSET
     pointer_derived_vars func {v}` by
    metis_tac[] >>
  fs[SUBSET_DEF]
QED

Theorem peak_target_restore_decode_fresh_suffix:
  peak_restore_region a b b0 i mids bk j /\ compile_state_ok b /\ shape_base_state b /\
  func.fn_blocks = all_blocks b /\ next.fn_blocks = all_blocks c /\
  extend_decode_window_ok func b0 i mids bk j /\
  peak_target_emit_step allowed b c /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  (!inst x. MEM inst (added_insts b c) /\ is_pointer_preserving_op inst.inst_opcode /\
     MEM x inst.inst_outputs ==> ~not_fresh_at b x) ==>
  ?b0' bk'. peak_restore_region a c b0' i mids bk' j /\
    b0'.bb_label = b0.bb_label /\ bk'.bb_label = bk.bb_label /\
    extend_decode_window_ok next b0' i mids bk' j
Proof
  strip_tac >>
  `cs_extends b c` by fs[peak_target_emit_step_def] >>
  `fn_insts func = state_insts b /\ fn_insts next = state_insts b ++ added_insts b c` by
    simp[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat, GSYM state_insts_def,
         state_insts_cs_extends] >>
  `!v. not_fresh_at b v ==>
       pointer_derived_vars next {v} INTER {x | not_fresh_at b x} SUBSET
         pointer_derived_vars func {v}` by
    (rpt strip_tac >> irule extend_decode_pointer_subset_old >> simp[] >> metis_tac[]) >>
  irule peak_target_restore_decode_transport >> simp[] >>
  qexistsl_tac [`allowed`, `b`, `func`] >> simp[]
QED

Theorem peak_target_region_step_compose:
  peak_target_region_step window allowed binds a b /\
  peak_target_region_step window allowed binds b c ==>
  peak_target_region_step window allowed binds a c
Proof
  strip_tac >>
  `peak_target_emit_step allowed a b /\ peak_target_emit_step allowed b c` by
    fs[peak_target_region_step_def] >>
  `cs_extends a b /\ cs_extends b c /\ compile_state_ok b /\ compile_state_ok c /\
   a.cs_next_label <= b.cs_next_label /\ b.cs_next_label <= c.cs_next_label` by
    fs[peak_target_emit_step_def] >>
  pure_rewrite_tac[peak_target_region_step_def] >>
  conj_tac >- metis_tac[peak_target_emit_compose] >>
  conj_tac >- (irule peak_open_region_step_labels_compose >> qexists_tac `b` >>
               fs[peak_target_region_step_def]) >>
  strip_tac >> drule_all peak_target_guard >> strip_tac >>
  fs[peak_target_region_step_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `peak_new_position b c bb j`
      >- (qpat_x_assum `!x i. peak_new_position b c x i /\
                           (EL i x.bb_instructions).inst_opcode = DALLOCA ==> _`
            (qspecl_then [`bb`, `j`] mp_tac) >> simp[] >>
          metis_tac[peak_restore_region_weaken_input]) >>
      drule_all peak_new_position_split >> strip_tac >>
      `(EL j old.bb_instructions).inst_opcode = DALLOCA` by metis_tac[] >>
      qpat_x_assum `!x i. peak_new_position a b x i /\
                       (EL i x.bb_instructions).inst_opcode = DALLOCA ==> _`
        (qspecl_then [`old`, `j`] mp_tac) >> simp[] >> strip_tac
      >- (disj1_tac >> irule peak_local_window_append >>
          qexistsl_tac [`ext`, `old`] >> simp[]) >>
      drule_all peak_target_restore_transport >> strip_tac >>
      `bb = b0'` by metis_tac[peak_new_position_data, peak_blocks_same_label] >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >> Cases_on `peak_new_position b c bk r`
  >- (qpat_x_assum `!x i. peak_new_position b c x i /\
                       (EL i x.bb_instructions).inst_opcode = SETFMP ==> _`
        (qspecl_then [`bk`, `r`] mp_tac) >> simp[] >> strip_tac >>
      qexistsl_tac [`b0`, `a'`, `mids`] >>
      metis_tac[peak_restore_region_weaken_input, peak_new_position_lift_later]) >>
  drule_all peak_new_position_split >> strip_tac >>
  `(EL r old.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
  qpat_x_assum `!x i. peak_new_position a b x i /\
                   (EL i x.bb_instructions).inst_opcode = SETFMP ==> _`
    (qspecl_then [`old`, `r`] mp_tac) >> simp[] >> strip_tac >>
  drule_all peak_target_restore_transport >> strip_tac >>
  `bk = bk'` by metis_tac[peak_new_position_data, peak_blocks_same_label] >>
  qexistsl_tac [`b0'`, `a'`, `mids`] >> gvs[] >>
  metis_tac[peak_new_position_lift_old]
QED

Theorem peak_target_region_step_fresh_label_scope:
  compile_state_ok st /\ fresh_label suffix st = (lbl,mid) /\
  peak_target_region_step window (lbl INSERT allowed) (lbl INSERT binds) mid fin ==>
  peak_target_region_step window allowed binds st fin
Proof
  strip_tac >>
  `peak_target_emit_step (lbl INSERT allowed) mid fin` by fs[peak_target_region_step_def] >>
  `peak_target_emit_step allowed st fin` by metis_tac[peak_target_emit_fresh_label_scope] >>
  `peak_target_emit_step allowed st mid /\ lbl IN compiler_labels_future st.cs_next_label DIFF
                                           compiler_labels_future mid.cs_next_label` by
    metis_tac[peak_emit_step_fresh_label, peak_target_emit_from_strong] >>
  `st.cs_current_bb = mid.cs_current_bb /\ st.cs_current_insts = mid.cs_current_insts /\
   all_blocks st = all_blocks mid` by
    (qpat_x_assum `fresh_label _ _ = _` mp_tac >> simp[fresh_label_def] >>
     strip_tac >> gvs[all_blocks_def]) >>
  `st.cs_next_label <= mid.cs_next_label /\ mid.cs_next_label <= fin.cs_next_label` by
    fs[peak_target_emit_step_def] >>
  `lbl NOTIN compiler_labels_future fin.cs_next_label` by
    (drule compiler_labels_future_antimono >> fs[SUBSET_DEF] >>
     metis_tac[compiler_labels_future_antimono, SUBSET_DEF, IN_DIFF]) >>
  `!bb j. peak_new_position st fin bb j <=> peak_new_position mid fin bb j` by
    simp[peak_new_position_def] >>
  `added_labels st fin = added_labels mid fin` by simp[added_labels_def] >>
  `EVERY (\l. l IN binds UNION (compiler_labels_future st.cs_next_label DIFF
             compiler_labels_future fin.cs_next_label)) (added_labels st fin)` by
    (fs[peak_target_region_step_def, EVERY_MEM] >>
     imp_res_tac compiler_labels_future_antimono >> fs[SUBSET_DEF, IN_DIFF] >> metis_tac[]) >>
  simp[peak_target_region_step_def] >> strip_tac >>
  `EVERY (\i. EVERY (\l. l NOTIN compiler_labels_future mid.cs_next_label)
        (extend_window_targets i)) (state_insts mid) /\
    (!l. l IN lbl INSERT allowed ==> l NOTIN compiler_labels_future mid.cs_next_label)` by
    (drule_all peak_target_guard >> fs[IN_DIFF] >> metis_tac[]) >>
  fs[peak_target_region_step_def] >>
  metis_tac[peak_restore_region_weaken_input]
QED

Theorem peak_target_region_bind[local]:
  peak_target_region_step window allowed binds st (SND (m st)) /\
  (!x s. compile_state_ok s ==> peak_target_region_step window allowed binds s (SND (f x s))) ==>
  peak_target_region_step window allowed binds st (SND (comp_bind m f st))
Proof
  Cases_on `m st` >> simp[comp_bind_def] >> strip_tac >>
  irule peak_target_region_step_compose >> goal_assum drule >>
  first_x_assum irule >> fs[peak_target_region_step_def, peak_target_emit_step_def]
QED

Theorem peak_target_region_ignore_bind[local]:
  peak_target_region_step window allowed binds st (SND (m st)) /\
  (!s. compile_state_ok s ==> peak_target_region_step window allowed binds s (SND (n s))) ==>
  peak_target_region_step window allowed binds st (SND (comp_ignore_bind m n st))
Proof
  simp[comp_ignore_bind_def, peak_target_region_bind]
QED

Theorem peak_target_region_mono[local]:
  allowed SUBSET more /\ binds SUBSET binds' /\ peak_target_region_step window allowed binds a b ==>
  peak_target_region_step window more binds' a b
Proof
  rw[peak_target_region_step_def] >> fs[EVERY_MEM, SUBSET_DEF] >>
  metis_tac[peak_target_emit_mono, SUBSET_DEF]
QED

Theorem peak_target_region_no_critical[local]:
  peak_target_emit_step allowed a b /\
  EVERY (\lbl. lbl IN binds UNION (compiler_labels_future a.cs_next_label DIFF
       compiler_labels_future b.cs_next_label)) (added_labels a b) /\
  EVERY (\i. i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP) (added_insts a b) ==>
  peak_target_region_step window allowed binds a b
Proof
  rw[peak_target_region_step_def] >>
  `cs_extends a b /\ compile_state_ok b` by fs[peak_target_emit_step_def] >>
  drule_all peak_new_position_added >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_target_region_emit[local]:
  compile_state_ok st /\ EVERY (\lbl. lbl IN allowed) (extend_window_targets i) /\
  i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP ==>
  peak_target_region_step window allowed binds st (SND (emit i st))
Proof
  strip_tac >> irule peak_target_region_no_critical >>
  simp[peak_target_emit_emit, peak_target_emit_deltas]
QED

Theorem peak_target_region_emit_helpers[local]:
  compile_state_ok st /\ opc <> DALLOCA /\ opc <> SETFMP /\
  EVERY (\lbl. lbl IN allowed) (extend_window_targets (mk_inst 0 opc ops [])) ==>
  peak_target_region_step window allowed binds st (SND (emit_op opc ops st)) /\
  peak_target_region_step window allowed binds st (SND (emit_void opc ops st)) /\
  peak_target_region_step window allowed binds st (SND (emit_inst opc ops outs st))
Proof
  strip_tac >> rewrite_tac[emit_op_def, emit_void_def, emit_inst_def] >>
  rpt (FIRST [
    conj_tac, gen_tac, disch_tac,
    irule peak_target_region_bind, irule peak_target_region_ignore_bind,
    CHANGED_TAC (simp[peak_region_step_primitives, peak_target_region_step_from_open]),
    irule peak_target_region_emit >> simp[Once peak_target_mk_inst_same_ops, mk_inst_opcode]])
QED

Theorem peak_target_region_step_rules:
  (compile_state_ok a ==> peak_target_region_step window allowed binds a a) /\
  (peak_target_region_step window allowed binds st (SND (m st)) /\
   (!x s. compile_state_ok s ==> peak_target_region_step window allowed binds s (SND (f x s))) ==>
    peak_target_region_step window allowed binds st (SND (comp_bind m f st))) /\
  (peak_target_region_step window allowed binds st (SND (m st)) /\
   (!s. compile_state_ok s ==> peak_target_region_step window allowed binds s (SND (n s))) ==>
    peak_target_region_step window allowed binds st (SND (comp_ignore_bind m n st))) /\
  (allowed SUBSET more /\ binds SUBSET binds' /\ peak_target_region_step window allowed binds a b ==>
    peak_target_region_step window more binds' a b) /\
  (peak_target_emit_step allowed a b /\
   EVERY (\lbl. lbl IN binds UNION (compiler_labels_future a.cs_next_label DIFF
         compiler_labels_future b.cs_next_label)) (added_labels a b) /\
   EVERY (\i. i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP) (added_insts a b) ==>
    peak_target_region_step window allowed binds a b) /\
  (compile_state_ok st ==> peak_target_region_step window allowed binds st (SND (comp_return x st))) /\
  (compile_state_ok st ==> peak_target_region_step window allowed binds st (SND (comp_get st))) /\
  (compile_state_ok st ==> peak_target_region_step window allowed binds st (SND (fresh_var st))) /\
  (compile_state_ok st ==> peak_target_region_step window allowed binds st (SND (fresh_id st))) /\
  (compile_state_ok st /\ fresh_label suffix st = (lbl,mid) ==>
    peak_target_region_step window allowed binds st mid /\ label_external mid lbl /\
    lbl IN compiler_labels_future st.cs_next_label DIFF
           compiler_labels_future mid.cs_next_label) /\
  (compile_state_ok st /\ label_external st lbl /\ lbl IN allowed /\ lbl IN binds /\
   new_block lbl st = (old,st') ==> peak_target_region_step window allowed binds st st') /\
  (compile_state_ok st /\ EVERY (\lbl. lbl IN allowed) (extend_window_targets i) /\
   i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP ==>
    peak_target_region_step window allowed binds st (SND (emit i st))) /\
  (compile_state_ok st /\ opc <> DALLOCA /\ opc <> SETFMP /\
   EVERY (\lbl. lbl IN allowed) (extend_window_targets (mk_inst 0 opc ops [])) ==>
    peak_target_region_step window allowed binds st (SND (emit_op opc ops st)) /\
    peak_target_region_step window allowed binds st (SND (emit_void opc ops st)) /\
    peak_target_region_step window allowed binds st (SND (emit_inst opc ops outs st)))
Proof
  conj_tac >- metis_tac[peak_region_step_refl, peak_target_region_step_from_open] >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_region_bind >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_region_ignore_bind >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_region_mono >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_region_no_critical >>
  conj_tac >- simp[peak_region_step_primitives, peak_target_region_step_from_open] >>
  conj_tac >- simp[peak_region_step_primitives, peak_target_region_step_from_open] >>
  conj_tac >- simp[peak_region_step_primitives, peak_target_region_step_from_open] >>
  conj_tac >- simp[peak_region_step_primitives, peak_target_region_step_from_open] >>
  conj_tac >- metis_tac[peak_region_step_primitives, peak_target_region_step_from_open] >>
  conj_tac >- metis_tac[peak_region_step_new_block, peak_target_region_step_from_open] >>
  conj_tac >- MATCH_ACCEPT_TAC peak_target_region_emit >>
  MATCH_ACCEPT_TAC peak_target_region_emit_helpers
QED

Theorem peak_target_anchor_label[local]:
  cs_extends a b /\ compile_state_ok b /\ peak_new_position a b b0 i /\
  EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label DIFF
                      compiler_labels_future b.cs_next_label) (added_labels a b) ==>
  (b0.bb_label = a.cs_current_bb /\ LENGTH a.cs_current_insts <= i \/
   b0.bb_label IN compiler_labels_future a.cs_next_label)
Proof
  strip_tac >> drule peak_new_position_data >> strip_tac >>
  Cases_on `b0.bb_label = a.cs_current_bb` >> simp[] >>
  `MEM b0.bb_label (added_labels a b)` by metis_tac[peak_position_old_block] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_target_region_step_to_emits:
  (!st x st'. compile_state_ok st /\ m st = (x,st') ==>
    peak_target_region_step window (peak_stmt_targets ce lc) {} st st') ==>
  emits_dalloca_regions window ce lc m
Proof
  strip_tac >> simp[emits_dalloca_regions_def] >>
  rpt gen_tac >> strip_tac >> first_x_assum drule_all >>
  `!lbl. lbl IN peak_stmt_targets ce lc ==> lbl NOTIN compiler_labels_future st.cs_next_label` by
    (Cases_on `lc` >> fs[peak_stmt_targets_def] >> metis_tac[]) >>
  simp[peak_target_region_step_def] >> strip_tac >>
  `cs_extends st st' /\ compile_state_ok st'` by fs[peak_target_emit_step_def] >>
  conj_tac
  >- (qpat_x_assum `!x i. peak_new_position st st' x i /\
                     (EL i x.bb_instructions).inst_opcode = DALLOCA ==> _` mp_tac >>
      simp[peak_new_position_def, peak_local_window_def, peak_restore_region_def, CONJ_ASSOC]) >>
  rpt gen_tac >> strip_tac >>
  `peak_new_position st st' bk r` by simp[peak_new_position_def] >>
  qpat_x_assum `!x i. peak_new_position st st' x i /\
                   (EL i x.bb_instructions).inst_opcode = SETFMP ==> _`
    (qspecl_then [`bk`, `r`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`b0`, `a`, `mids`] >> fs[peak_restore_region_def] >>
  irule peak_target_anchor_label >> qexists_tac `st'` >> simp[]
QED

Definition peak_decode_region_step_def:
  peak_decode_region_step reserved allowed a b <=>
    peak_target_emit_step allowed a b /\
    extend_pointer_output_frame reserved a b /\
    (EVERY (not_fresh_at a) reserved /\
     EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
       (extend_window_targets i)) (state_insts a) /\
     (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) ==>
     !closing r. peak_new_position a b closing r /\
       (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
       ?opening j mids root. peak_restore_region a b opening j mids closing r /\
         peak_new_position a b opening j /\
         (EL j opening.bb_instructions).inst_outputs = [root] /\
         extend_copy_window_frame a b root (extend_copy_window_slices opening j mids closing r))
End

Theorem peak_decode_restore_transport[local]:
  peak_restore_region a b opening j mids closing r /\
  peak_new_position a b opening j /\
  (EL j opening.bb_instructions).inst_outputs = [root] /\
  extend_copy_window_frame a b root (extend_copy_window_slices opening j mids closing r) /\
  compile_state_ok b /\ cs_extends a b /\ peak_target_emit_step allowed b c /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  extend_pointer_output_frame reserved b c /\ EVERY (not_fresh_at a) reserved ==>
  ?opening' closing'. peak_restore_region a c opening' j mids closing' r /\
    peak_new_position a c opening' j /\
    closing'.bb_label = closing.bb_label /\ MEM closing' (all_blocks c) /\
    (EL j opening'.bb_instructions).inst_outputs = [root] /\
    extend_copy_window_frame a c root (extend_copy_window_slices opening' j mids closing' r)
Proof
  strip_tac >> drule_all peak_target_restore_transport >> strip_tac >>
  `compile_state_ok c /\ cs_extends b c` by fs[peak_target_emit_step_def] >>
  `MEM opening (all_blocks b) /\ MEM closing (all_blocks b) /\
    j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  `r <= LENGTH closing.bb_instructions` by decide_tac >>
  `(opening = closing <=> b0' = bk') /\ (opening <> closing ==> p = [])` by
    (conj_tac >- metis_tac[peak_blocks_same_label] >>
     strip_tac >>
     `MEM opening b.cs_blocks` by fs[peak_restore_region_def] >>
     `MEM opening (all_blocks c)` by
       metis_tac[peak_finished_blocks_extend, peak_finished_block_in_stream] >>
     `b0' = opening` by metis_tac[peak_blocks_same_label] >> fs[]) >>
  `peak_new_position a c b0' j` by metis_tac[peak_new_position_lift_old] >>
  qexistsl_tac [`b0'`, `bk'`] >> simp[EL_APPEND_EQN] >>
  drule_all extend_copy_window_slices_append >> simp[] >>
  strip_tac >> metis_tac[extend_copy_window_frame_append]
QED

Theorem peak_decode_region_step_compose:
  peak_decode_region_step reserved allowed a b /\ peak_decode_region_step reserved allowed b c ==>
  peak_decode_region_step reserved allowed a c
Proof
  simp[peak_decode_region_step_def] >> strip_tac >>
  conj_tac >- metis_tac[peak_target_emit_compose] >>
  conj_tac >- metis_tac[extend_pointer_output_frame_compose] >>
  strip_tac >> drule_all peak_target_guard >> strip_tac >>
  `cs_extends a b /\ cs_extends b c /\ compile_state_ok b /\ compile_state_ok c /\
   a.cs_next_var <= b.cs_next_var /\ a.cs_next_label <= b.cs_next_label` by
     fs[peak_target_emit_step_def, extend_pointer_output_frame_def, ci_mono_def] >>
  `EVERY (not_fresh_at b) reserved` by (fs[EVERY_MEM] >> metis_tac[not_fresh_at_mono]) >>
  fs[] >> rpt gen_tac >> strip_tac >>
  Cases_on `peak_new_position b c closing r`
  >- (qpat_x_assum `!closing r. peak_new_position b c closing r /\ _ ==> _`
        drule_all >> strip_tac >>
      metis_tac[peak_restore_region_weaken_input, peak_new_position_lift_later,
                extend_copy_window_frame_prepend]) >>
  drule_all peak_new_position_split >> strip_tac >>
  `(EL r old.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
  qpat_x_assum `!closing r. peak_new_position a b closing r /\ _ ==> _`
    drule_all >> strip_tac >>
  drule_all peak_decode_restore_transport >> strip_tac >>
  `closing = closing'` by metis_tac[peak_new_position_data, peak_blocks_same_label] >>
  metis_tac[]
QED

Theorem peak_decode_region_step_no_restore:
  peak_target_emit_step allowed a b /\ extend_pointer_output_frame reserved a b /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b) ==>
  peak_decode_region_step reserved allowed a b
Proof
  simp[peak_decode_region_step_def] >> strip_tac >>
  `cs_extends a b /\ compile_state_ok b` by fs[peak_target_emit_step_def] >>
  rpt strip_tac >> drule_all peak_new_position_added >> fs[EVERY_MEM] >> metis_tac[]
QED

Definition peak_scoped_restore_def:
  peak_scoped_restore a b opening j mids closing r root <=>
    peak_restore_region a b opening j mids closing r /\
    peak_new_position a b opening j /\
    (EL j opening.bb_instructions).inst_outputs = [root] /\
    (!P. extend_copy_reads P (inl_restore_interior opening j mids closing r) ==>
      EVERY (extend_copy_asserts P) (extend_copy_window_slices opening j mids closing r)) /\
    ?ready restored.
      cs_extends a ready /\ a.cs_next_var <= ready.cs_next_var /\
      opening.bb_label = ready.cs_current_bb /\
      TAKE j opening.bb_instructions = ready.cs_current_insts /\
      shape_base_state ready /\
      (!w. MEM (Var w) (EL j opening.bb_instructions).inst_operands ==>
           not_fresh_at ready w) /\
      peak_window_assignment ready opening j mids closing r /\
      added_insts ready restored =
        [EL j opening.bb_instructions] ++ inl_restore_interior opening j mids closing r ++
        [EL r closing.bb_instructions] /\
      extend_copy_output_frame [] ready restored /\
      cs_extends restored b /\ restored.cs_next_var <= b.cs_next_var /\
      (!v. ~not_fresh_at ready v /\ not_fresh_at restored v ==>
        EVERY (\i. ~MEM (Var v) i.inst_operands) (added_insts restored b))
End

Definition peak_scope_step_def:
  peak_scope_step allowed a b <=>
    peak_target_emit_step allowed a b /\ a.cs_next_var <= b.cs_next_var /\
    (EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
       (extend_window_targets i)) (state_insts a) /\
     (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) ==>
     !closing r. peak_new_position a b closing r /\
       (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
       ?opening j mids root. peak_scoped_restore a b opening j mids closing r root)
End

Theorem peak_scope_step_no_restore:
  peak_target_emit_step allowed a b /\ a.cs_next_var <= b.cs_next_var /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b) ==>
  peak_scope_step allowed a b
Proof
  simp[peak_scope_step_def] >> strip_tac >>
  `cs_extends a b /\ compile_state_ok b` by fs[peak_target_emit_step_def] >>
  rpt strip_tac >> drule_all peak_new_position_added >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_scope_step_extend_array:
  compile_state_ok a /\ shape_base_state a /\
  loweringShapeProps$cenv_shape_mode_ok F a ce /\
  loweringShapeProps$value_shape_ok a vv /\ plain_operand a dst ==>
  peak_scope_step {} a (SND (compile_extend_array ce dst loc el cap sty vv a))
Proof
  strip_tac >> Cases_on `compile_extend_array ce dst loc el cap sty vv a` >>
  rename1 `compile_extend_array ce dst loc el cap sty vv a = (x,b)` >>
  drule_all peak_compile_extend_array_step >> strip_tac >>
  `peak_target_emit_step {} a b` by fs[peak_region_step_def, peak_target_emit_from_strong] >>
  `a.cs_next_var <= b.cs_next_var` by
    (`extend_copy_outputs [] (compile_extend_array ce dst loc el cap sty vv)` by
       simp[peak_extend_array_outputs] >>
     fs[extend_copy_outputs_def] >>
     first_x_assum (qspec_then `a` mp_tac) >> simp[] >>
     simp[extend_copy_output_frame_def, ci_mono_def]) >>
  simp[peak_scope_step_def] >> rpt strip_tac >>
  drule_all peak_compile_extend_array_emission >> strip_tac >>
  rename1 `peak_restore_region a b opening j mids closing r` >>
  qexistsl_tac [`opening`,`j`,`mids`,`root`] >>
  simp[peak_scoped_restore_def] >>
  conj_tac >-
   (fs[extend_copy_window_frame_def, extend_copy_window_slices_flat]) >>
  qexistsl_tac [`ready`,`b`] >>
  simp[cs_extends_refl, added_insts_def, DROP_LENGTH_NIL] >>
  fs[extend_copy_output_frame_def, ci_mono_def]
QED

Triviality peak_scoped_restore_prepend:
  peak_scoped_restore b c opening j mids closing r root /\
  cs_extends a b /\ cs_extends b c /\ compile_state_ok c /\
  a.cs_next_var <= b.cs_next_var /\ a.cs_next_label <= b.cs_next_label ==>
  peak_scoped_restore a c opening j mids closing r root
Proof
  simp[peak_scoped_restore_def] >> strip_tac >>
  conj_tac >- metis_tac[peak_restore_region_weaken_input] >>
  conj_tac >- metis_tac[peak_new_position_lift_later] >>
  qexistsl_tac [`ready`,`restored`] >>
  simp[] >> metis_tac[cs_extends_trans, LESS_EQ_TRANS]
QED

Triviality peak_scoped_restore_append:
  peak_scoped_restore a b opening j mids closing r root /\
  compile_state_ok b /\ cs_extends a b /\ peak_target_emit_step allowed b c /\
  b.cs_next_var <= c.cs_next_var /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  (!v. ~not_fresh_at a v /\ not_fresh_at b v ==>
    EVERY (\i. ~MEM (Var v) i.inst_operands) (added_insts b c)) ==>
  ?opening' closing'. peak_scoped_restore a c opening' j mids closing' r root /\
    closing'.bb_label = closing.bb_label /\ MEM closing' (all_blocks c)
Proof
  simp[peak_scoped_restore_def] >> strip_tac >>
  drule_all peak_target_restore_transport >> strip_tac >>
  `cs_extends b c /\ compile_state_ok c` by fs[peak_target_emit_step_def] >>
  `MEM opening (all_blocks b) /\ MEM closing (all_blocks b) /\
    j < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  `(opening = closing <=> b0' = bk') /\ (opening <> closing ==> p = [])` by
    (conj_tac >- metis_tac[peak_blocks_same_label] >>
     strip_tac >>
     `MEM opening b.cs_blocks` by fs[peak_restore_region_def] >>
     `MEM opening (all_blocks c)` by
       metis_tac[peak_finished_blocks_extend, peak_finished_block_in_stream] >>
     `b0' = opening` by metis_tac[peak_blocks_same_label] >> fs[]) >>
  `r <= LENGTH closing.bb_instructions` by decide_tac >>
  drule_all extend_copy_window_slices_append >> strip_tac >>
  `inl_restore_interior b0' j mids bk' r = inl_restore_interior opening j mids closing r` by
    metis_tac[extend_copy_window_slices_flat] >>
  `opening <> closing ==> b0' = opening` by
    (strip_tac >> `MEM opening b.cs_blocks` by fs[peak_restore_region_def] >>
     metis_tac[peak_finished_blocks_extend, peak_finished_block_in_stream, peak_blocks_same_label]) >>
  `~MEM closing mids /\ ~MEM bk' mids` by
    metis_tac[peak_restore_region_def, restore_window_endpoints_outside_mids] >>
  `peak_window_assignment ready b0' j mids bk' r` by
    (irule peak_window_assignment_append >> simp[] >>
     qexistsl_tac [`closing`,`opening`,`q`] >> simp[]) >>
  `peak_new_position a c b0' j` by metis_tac[peak_new_position_lift_old] >>
  qexistsl_tac [`b0'`,`bk'`] >> simp[EL_APPEND_EQN, TAKE_APPEND1] >>
  qexistsl_tac [`ready`,`restored`] >> simp[EL_APPEND_EQN, TAKE_APPEND1] >>
  `cs_extends restored c /\ restored.cs_next_var <= c.cs_next_var` by
    metis_tac[cs_extends_trans, LESS_EQ_TRANS] >>
  simp[] >> rpt strip_tac >>
  `added_insts restored c = added_insts restored b ++ added_insts b c` by
    (irule added_insts_append >> simp[]) >>
  simp[EVERY_APPEND] >>
  `~not_fresh_at a v /\ not_fresh_at b v` by metis_tac[not_fresh_at_mono] >>
  res_tac
QED

Theorem peak_scope_step_compose:
  peak_scope_step allowed a b /\ peak_scope_step allowed b c /\
  (!closing r v. peak_new_position a b closing r /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP /\
    ~not_fresh_at a v /\ not_fresh_at b v ==>
    EVERY (\i. ~MEM (Var v) i.inst_operands) (added_insts b c)) ==>
  peak_scope_step allowed a c
Proof
  simp[peak_scope_step_def] >> strip_tac >>
  conj_tac >- metis_tac[peak_target_emit_compose] >>
  strip_tac >> drule_all peak_target_guard >> strip_tac >>
  `cs_extends a b /\ cs_extends b c /\ compile_state_ok b /\ compile_state_ok c /\
    a.cs_next_label <= b.cs_next_label` by fs[peak_target_emit_step_def] >>
  fs[] >> rpt gen_tac >> strip_tac >>
  Cases_on `peak_new_position b c closing r`
  >- (qpat_x_assum `!closing r. peak_new_position b c closing r /\ _ ==> _`
        drule_all >> strip_tac >>
      metis_tac[peak_scoped_restore_prepend]) >>
  drule_all peak_new_position_split >> strip_tac >>
  `(EL r old.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
  qpat_x_assum `!closing r. peak_new_position a b closing r /\ _ ==> _`
    drule_all >> strip_tac >>
  `!v. ~not_fresh_at a v /\ not_fresh_at b v ==>
      EVERY (\i. ~MEM (Var v) i.inst_operands) (added_insts b c)` by
    (rpt strip_tac >> first_x_assum irule >> metis_tac[]) >>
  drule_all peak_scoped_restore_append >> strip_tac >>
  `closing = closing'` by metis_tac[peak_new_position_data, peak_blocks_same_label] >>
  metis_tac[]
QED

Theorem peak_scope_step_prepend_no_restore:
  peak_target_emit_step allowed a b /\ a.cs_next_var <= b.cs_next_var /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b) /\
  peak_scope_step allowed b c ==>
  peak_scope_step allowed a c
Proof
  strip_tac >>
  `cs_extends a b /\ compile_state_ok b` by fs[peak_target_emit_step_def] >>
  irule peak_scope_step_compose >> qexists_tac `b` >>
  simp[peak_scope_step_no_restore] >> rpt strip_tac >>
  drule_all peak_new_position_added >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_scope_step_append_avoiding:
  peak_scope_step allowed a b /\ peak_scope_step allowed b c /\
  (!v. ~not_fresh_at a v /\ not_fresh_at b v ==>
    EVERY (\i. ~MEM (Var v) i.inst_operands) (added_insts b c)) ==>
  peak_scope_step allowed a c
Proof
  strip_tac >> irule peak_scope_step_compose >> qexists_tac `b` >> simp[]
QED

Theorem peak_scope_step_widen:
  allowed SUBSET larger /\ peak_scope_step allowed a b ==>
  peak_scope_step larger a b
Proof
  simp[peak_scope_step_def] >>
  metis_tac[peak_target_emit_mono, SUBSET_DEF]
QED

Theorem peak_scope_step_fresh_label:
  compile_state_ok a /\ fresh_label suffix a = (lbl,b) /\
  peak_scope_step (lbl INSERT allowed) b c ==>
  peak_scope_step allowed a c
Proof
  strip_tac >>
  `peak_target_emit_step (lbl INSERT allowed) b c /\
    b.cs_next_var <= c.cs_next_var` by fs[peak_scope_step_def] >>
  `peak_target_emit_step allowed a c` by metis_tac[peak_target_emit_fresh_label_scope] >>
  `peak_target_emit_step allowed a b /\ lbl IN compiler_labels_future a.cs_next_label DIFF
                                            compiler_labels_future b.cs_next_label` by
    metis_tac[peak_emit_step_fresh_label, peak_target_emit_from_strong] >>
  `a.cs_current_bb = b.cs_current_bb /\ a.cs_current_insts = b.cs_current_insts /\
    all_blocks a = all_blocks b /\ a.cs_next_var = b.cs_next_var` by
    gvs[fresh_label_def, all_blocks_def] >>
  `cs_extends a b /\ cs_extends b c /\ compile_state_ok c /\
    a.cs_next_label <= b.cs_next_label` by fs[peak_target_emit_step_def] >>
  `!bb j. peak_new_position a c bb j <=> peak_new_position b c bb j` by
    simp[peak_new_position_def] >>
  simp[peak_scope_step_def] >> strip_tac >>
  drule_all peak_target_guard >> strip_tac >>
  `!l. l IN lbl INSERT allowed ==> l NOTIN compiler_labels_future b.cs_next_label` by
    (fs[IN_DIFF] >> metis_tac[]) >>
  fs[peak_scope_step_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ ==> !closing r. peak_new_position b c closing r /\ _ ==> _`
    (fn th => mp_tac (MP th (Q.ASSUME
      `!l. l = lbl \/ l IN allowed ==> l NOTIN compiler_labels_future b.cs_next_label`))) >>
  disch_then (qspecl_then [`closing`, `r`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`opening`,`j`,`mids`,`root`] >>
  irule peak_scoped_restore_prepend >> simp[] >> qexists_tac `b` >> simp[]
QED

Theorem peak_decode_region_step_extend_array:
  compile_state_ok a ==>
  peak_decode_region_step reserved {} a (SND (compile_extend_array ce dst loc el cap sty vv a))
Proof
  strip_tac >> Cases_on `compile_extend_array ce dst loc el cap sty vv a` >>
  rename1 `compile_extend_array ce dst loc el cap sty vv a = (v,b)` >>
  drule_all peak_compile_extend_array_step >> strip_tac >>
  simp[peak_decode_region_step_def] >>
  `peak_target_emit_step {} a b` by
    fs[peak_region_step_def, peak_target_emit_from_strong] >>
  simp[] >> conj_tac
  >- (`extend_pointer_outputs [] (compile_extend_array ce dst loc el cap sty vv)` by
        (irule extend_pointer_outputs_from_copy >> simp[peak_extend_array_outputs]) >>
      `extend_pointer_output_frame [] a b` by
        (fs[extend_pointer_outputs_def] >> metis_tac[pairTheory.SND]) >>
      fs[extend_pointer_output_frame_def] >> metis_tac[]) >>
  rpt strip_tac >> drule_all peak_compile_extend_array_window_frame >> metis_tac[]
QED

Theorem peak_decode_region_step_widen:
  allowed SUBSET more /\ peak_decode_region_step reserved allowed a b ==>
  peak_decode_region_step reserved more a b
Proof
  simp[peak_decode_region_step_def] >> strip_tac >>
  conj_tac >- metis_tac[peak_target_emit_mono] >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_decode_region_step_fresh_var:
  compile_state_ok a /\ fresh_var a = (v,b) /\
  peak_decode_region_step (v::reserved) allowed b c ==>
  peak_decode_region_step reserved allowed a c
Proof
  strip_tac >>
  `peak_target_emit_step allowed b c /\ extend_pointer_output_frame (v::reserved) b c` by
    fs[peak_decode_region_step_def] >>
  `peak_emit_step allowed a b` by metis_tac[peak_emit_step_fresh_var, pairTheory.SND] >>
  `peak_target_emit_step allowed a b` by simp[peak_target_emit_from_strong] >>
  `ci_mono a b /\ ci_mono b c /\ a.cs_next_var <= b.cs_next_var /\
    b.cs_next_var <= c.cs_next_var /\ cs_extends a b /\ cs_extends b c` by
    (fs[fresh_var_def, extend_pointer_output_frame_def, ci_mono_def,
        cs_extends_def, peak_target_emit_step_def] >> gvs[]) >>
  `b.cs_next_var = a.cs_next_var + 1 /\ v = STRING #"%" (toString a.cs_next_var) /\
    all_blocks a = all_blocks b /\ a.cs_current_bb = b.cs_current_bb /\
    a.cs_current_insts = b.cs_current_insts /\ a.cs_next_label = b.cs_next_label` by
    gvs[fresh_var_def, all_blocks_def] >>
  `not_fresh_at b v /\ ~not_fresh_at a v` by metis_tac[fresh_output_props] >>
  `state_insts a = state_insts b` by simp[state_insts_def] >>
  `added_insts a c = added_insts b c` by simp[added_insts_def] >>
  `!bb j. peak_new_position a c bb j <=> peak_new_position b c bb j` by
    simp[peak_new_position_def] >>
  `!w. not_fresh_at a w ==> not_fresh_at b w` by metis_tac[not_fresh_at_mono] >>
  simp[peak_decode_region_step_def] >>
  conj_tac >- metis_tac[peak_target_emit_compose] >>
  conj_tac
  >- (`ci_mono a c` by metis_tac[ci_mono_trans] >>
      `not_fresh_at c v` by metis_tac[not_fresh_at_mono] >>
      fs[extend_pointer_output_frame_def] >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `!i w. MEM i (added_insts b c) /\ _ ==> _` drule_all >> strip_tac >>
      metis_tac[]) >>
  strip_tac >>
  `EVERY (not_fresh_at b) reserved` by
    (fs[EVERY_MEM] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  fs[peak_decode_region_step_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!closing r. peak_new_position b c closing r /\ _ ==> _`
    drule_all >> strip_tac >>
  `extend_pointer_output_frame [] a b` by
    simp[extend_pointer_output_frame_def, added_insts_def] >>
  qexistsl_tac [`opening`, `j`, `mids`, `root`] >> simp[] >> conj_tac
  >- (irule peak_restore_region_weaken_input >> qexists_tac `b` >> simp[]) >>
  irule extend_copy_window_frame_prepend >> qexistsl_tac [`b`, `[]`] >> simp[]
QED

Theorem peak_decode_region_step_fresh_label:
  compile_state_ok a /\ fresh_label suffix a = (lbl,b) /\
  peak_decode_region_step reserved (lbl INSERT allowed) b c ==>
  peak_decode_region_step reserved allowed a c
Proof
  strip_tac >>
  `peak_target_emit_step (lbl INSERT allowed) b c /\ extend_pointer_output_frame reserved b c` by
    fs[peak_decode_region_step_def] >>
  `peak_target_emit_step allowed a c` by metis_tac[peak_target_emit_fresh_label_scope] >>
  `peak_target_emit_step allowed a b /\ lbl IN compiler_labels_future a.cs_next_label DIFF
                                            compiler_labels_future b.cs_next_label` by
    metis_tac[peak_emit_step_fresh_label, peak_target_emit_from_strong] >>
  `a.cs_current_bb = b.cs_current_bb /\ a.cs_current_insts = b.cs_current_insts /\
    all_blocks a = all_blocks b /\ a.cs_next_var = b.cs_next_var` by
    gvs[fresh_label_def, all_blocks_def] >>
  `extend_pointer_output_frame reserved a b` by
    (simp[extend_pointer_output_frame_def, added_insts_def, state_insts_def] >>
     metis_tac[ci_mono_fresh_label, pairTheory.SND]) >>
  `cs_extends b c /\ a.cs_next_label <= b.cs_next_label` by fs[peak_target_emit_step_def] >>
  `!bb j. peak_new_position a c bb j <=> peak_new_position b c bb j` by
    simp[peak_new_position_def] >>
  simp[peak_decode_region_step_def] >>
  conj_tac >- metis_tac[extend_pointer_output_frame_compose] >>
  strip_tac >> drule_all peak_target_guard >> strip_tac >>
  `EVERY (not_fresh_at b) reserved` by fs[EVERY_MEM, not_fresh_at_def] >>
  `!l. l IN lbl INSERT allowed ==> l NOTIN compiler_labels_future b.cs_next_label` by
    (fs[IN_DIFF] >> metis_tac[]) >>
  fs[peak_decode_region_step_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ ==> !closing r. peak_new_position b c closing r /\ _ ==> _`
    (fn th => mp_tac (MP th (Q.ASSUME
      `!l. l = lbl \/ l IN allowed ==> l NOTIN compiler_labels_future b.cs_next_label`))) >>
  disch_then (qspecl_then [`closing`, `r`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`opening`, `j`, `mids`, `root`] >> simp[] >> conj_tac
  >- (irule peak_restore_region_weaken_input >> qexists_tac `b` >> simp[]) >>
  irule extend_copy_window_frame_prepend >> qexistsl_tac [`b`, `reserved`] >> simp[]
QED

Theorem peak_target_region_unrestricted_no_restore:
  peak_target_emit_step allowed a b /\
  EVERY (\l. l IN binds UNION
    (compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label))
    (added_labels a b) /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b) ==>
  peak_target_region_step (\chunk k. T) allowed binds a b
Proof
  simp[peak_target_region_step_def] >> strip_tac >>
  `cs_extends a b /\ compile_state_ok b` by fs[peak_target_emit_step_def] >>
  strip_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >> disj1_tac >>
      drule peak_new_position_data >> strip_tac >> simp[peak_local_window_def] >>
      qexistsl_tac [`[]`, `bb.bb_instructions`, `[]`, `j`] >> simp[]) >>
  rpt gen_tac >> strip_tac >> drule_all peak_new_position_added >>
  fs[EVERY_MEM] >> metis_tac[]
QED
