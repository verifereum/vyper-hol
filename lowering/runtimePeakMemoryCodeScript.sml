(* Block-local allocation windows in the runtime compiler's emitted code. *)
Theory runtimePeakMemoryCode
Ancestors
  loweringShapeDefs loweringStateRelDefs stmtLowering bodyFullExtendCodeCuts abiEncoder
  runtimePeakMemorySourceGate compileEnv context venomInst exprLoweringProps
  compilerInstructionSuffix exprSafeOperand loweringShapeProps fragExec
  builtinSystem builtinCreate builtinSimple dallocaCalldata dallocaCreateCopy
  dallocaCreateGeometry loweringBudgetAccountCodes
  emitHelper emitHelperProps exprSimRawCallCalldata loweringBudgetDallocaWindows
  loweringPackageInsts vyperCompiler compileUnit
  lowerDloadPtrRawReachable venomExecProofs extendRestoreGeometry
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

Theorem function_dalloca_windows_order_abi_encode_blocks_with_restore:
  function_dalloca_windows window (func with fn_blocks := blocks) /\
  (!bk r. MEM bk blocks /\ r < LENGTH bk.bb_instructions /\
     (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
     ?b0 i mids. extend_restore_ok blocks b0 i mids bk r /\
       witness (EL i b0.bb_instructions) (inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions)) /\
  func.fn_blocks = order_abi_encode_blocks blocks ==>
  function_dalloca_windows window func /\
  !bk r. MEM bk func.fn_blocks /\ r < LENGTH bk.bb_instructions /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids. extend_restore_ok func.fn_blocks b0 i mids bk r /\
      witness (EL i b0.bb_instructions) (inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions)
Proof
  strip_tac >> fs[function_dalloca_windows_def, dalloca_region_at_def,
    loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM,
    order_abi_encode_blocks_mem, order_abi_encode_blocks_entry]
QED

Theorem function_dalloca_windows_order_abi_encode_blocks:
  function_dalloca_windows window (func with fn_blocks := blocks) /\
  func.fn_blocks = order_abi_encode_blocks blocks ==>
  function_dalloca_windows window func
Proof
  mp_tac (Q.INST [`witness` |-> `\_ _ _. T`]
    function_dalloca_windows_order_abi_encode_blocks_with_restore) >>
  simp[function_dalloca_windows_def] >> metis_tac[]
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
      EVERY (\v. ?n. st.cs_next_var <= n /\ n < st'.cs_next_var /\
        v = STRING #"%" (toString n)) i.inst_outputs /\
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

Theorem peak_emit_slice_subsets:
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

Theorem peak_emit_step_compose:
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

Theorem peak_blocks_same_label:
  compile_state_ok st /\ MEM bb (all_blocks st) /\ MEM bb' (all_blocks st) /\
  bb.bb_label = bb'.bb_label ==> bb = bb'
Proof
  strip_tac >> drule peak_block_labels_distinct >> strip_tac >>
  fs[EL_ALL_DISTINCT_EL_EQ, MEM_EL] >>
  first_x_assum (qspecl_then [`n`, `n'`] mp_tac) >> simp[EL_MAP] >> gvs[]
QED

Theorem peak_bound_block_not_future:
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

Theorem peak_copy_steps_separate_jump_targets:
  peak_copy_step a b /\ peak_copy_step b c ==>
  (!i lbl. MEM i (added_insts a b) /\ MEM lbl (added_labels b c) ==>
    ~MEM lbl (extend_window_targets i)) /\
  (!i lbl. MEM i (added_insts b c) /\ MEM lbl (added_labels a b) ==>
    ~MEM lbl (extend_window_targets i))
Proof
  strip_tac >>
  `cs_extends a b /\ cs_extends b c /\ compile_state_ok c` by
    fs[peak_copy_step_def, peak_emit_step_def] >>
  `MAP (\bb. bb.bb_label) (all_blocks c) =
    (MAP (\bb. bb.bb_label) (all_blocks a) ++ added_labels a b) ++ added_labels b c`
    by metis_tac[block_labels_cs_extends] >>
  `!lbl. MEM lbl (added_labels a b) ==> ~MEM lbl (added_labels b c)` by
    (drule externalEntryShapeTheory.compile_state_ok_all_blocks_distinct >>
     simp[ALL_DISTINCT_APPEND] >> metis_tac[MEM_APPEND]) >>
  fs[peak_copy_step_def, EVERY_MEM] >> metis_tac[peak_window_target_successor]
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
      EVERY (\v. ?n. floor <= n /\ n < b.cs_next_var /\ v = STRING #"%" (toString n))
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
  fs[EVERY_MEM] >> metis_tac[LESS_LESS_EQ_TRANS]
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

Theorem peak_copy_step_compose:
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

Definition peak_copy_action_def[local]:
  peak_copy_action m <=>
    !a. compile_state_ok a ==> peak_copy_step a (SND (m a))
End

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
  simp[compile_store_bytestring_def, compile_bytestring_copy_len_def,
       compile_bytestring_rounded_len_def, comp_bind_assoc,
       fragFuelTheory.comp_bind_return] >>
  rpt (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
       simp[] >> rpt gen_tac)
QED

Theorem peak_bound_labels_append:
  cs_extends a b ==>
  bound_labels b = bound_labels a UNION set (added_labels a b)
Proof
  strip_tac >> drule block_labels_cs_extends >>
  disch_then (mp_tac o AP_TERM ``set : string list -> string set``) >>
  simp[bound_labels_def, all_blocks_def, MAP_APPEND, MAP_REVERSE,
       LIST_TO_SET_APPEND, UNION_COMM, EXTENSION] >> metis_tac[]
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
  peak_copy_stage floor reserved allowed pending opened empty m <=>
    !a. compile_state_ok a /\ floor <= a.cs_next_var /\ reserved <= a.cs_next_var /\
        EVERY (label_external a) (opened ++ pending) ==>
      let b = SND (m a) in
        peak_copy_open floor allowed a b /\
        EVERY (label_external b) pending /\
        EVERY (\lbl. lbl IN set (added_labels a b)) opened /\
        (empty ==> b.cs_current_insts = [])
End

Theorem peak_copy_stage_bind_result[local]:
  peak_copy_stage floor reserved allowed (opened2 ++ pending) opened1 F m /\
  (!a. P (FST (m a))) /\
  (!x. P x ==> peak_copy_stage floor reserved allowed pending opened2 empty (f x)) ==>
  peak_copy_stage floor reserved allowed pending (opened1 ++ opened2) empty (comp_bind m f)
Proof
  simp[peak_copy_stage_def, EVERY_APPEND] >> rpt strip_tac >>
  Cases_on `m a` >> fs[comp_bind_def] >>
  rename1 `m a = (x,b)` >>
  qpat_x_assum `!a. _ ==> _` (qspec_then `a` mp_tac) >> simp[] >> strip_tac >>
  `compile_state_ok b /\ floor <= b.cs_next_var /\
   reserved <= b.cs_next_var /\ cs_extends a b` by
    (fs[peak_copy_open_def, peak_emit_step_def] >> decide_tac) >>
  `P x` by metis_tac[pairTheory.FST] >>
  qpat_x_assum `!x. P x ==> _` (qspec_then `x` mp_tac) >>
  simp[] >> disch_then (qspec_then `b` mp_tac) >> simp[] >> strip_tac
  >- metis_tac[peak_copy_open_compose] >>
  `cs_extends b (SND (f x b))` by fs[peak_copy_open_def, peak_emit_step_def] >>
  drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem peak_copy_stage_bind[local]:
  peak_copy_stage floor reserved allowed (opened2 ++ pending) opened1 F m /\
  (!x. peak_copy_stage floor reserved allowed pending opened2 empty (f x)) ==>
  peak_copy_stage floor reserved allowed pending (opened1 ++ opened2) empty (comp_bind m f)
Proof
  strip_tac >> irule peak_copy_stage_bind_result >> simp[] >>
  qexists_tac `\_. T` >> simp[]
QED

Theorem peak_copy_stage_keep_bind[local]:
  peak_copy_stage floor reserved allowed (opened ++ pending) [] F m /\
  (!x. peak_copy_stage floor reserved allowed pending opened empty (f x)) ==>
  peak_copy_stage floor reserved allowed pending opened empty (comp_bind m f)
Proof
  metis_tac[peak_copy_stage_bind, APPEND]
QED

Theorem peak_copy_stage_keep_ignore[local]:
  peak_copy_stage floor reserved allowed (opened ++ pending) [] F m /\
  peak_copy_stage floor reserved allowed pending opened empty n ==>
  peak_copy_stage floor reserved allowed pending opened empty (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, peak_copy_stage_keep_bind]
QED

Theorem peak_copy_stage_lift[local]:
  peak_copy_action m ==> peak_copy_stage floor reserved allowed pending [] F m
Proof
  simp[peak_copy_action_def, peak_copy_stage_def] >> rpt strip_tac
  >- (irule peak_copy_open_weaken >> qexistsl_tac [`{}`, `a.cs_next_var`] >>
      fs[peak_copy_closed]) >>
  fs[EVERY_MEM] >> metis_tac[peak_copy_closed_preserves_external]
QED

Theorem peak_copy_stage_inst[local]:
  ~MEM opc [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
            INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI] /\
  EVERY (\v. ?n. floor <= n /\ n < reserved /\ v = STRING #"%" (toString n)) outs /\
  EVERY (\l. l IN allowed) (get_successors (mk_inst 0 opc ops outs)) ==>
  peak_copy_stage floor reserved allowed pending [] F (emit_inst opc ops outs)
Proof
  strip_tac >> simp[peak_copy_stage_def] >> rpt strip_tac >>
  qabbrev_tac `b = SND (emit_inst opc ops outs a)` >>
  `SND (emit_inst opc ops outs a) = b` by simp[Abbr `b`] >>
  drule peak_copy_emit_inst_data >> strip_tac >>
  `EVERY (\l. l IN allowed) (get_successors (mk_inst 0 opc ops []))` by
    fs[get_successors_def, mk_inst_def] >>
  `peak_emit_step allowed a b` by simp[Abbr `b`, peak_emit_step_emit_helpers] >>
  fs[peak_copy_open_def, get_successors_def, mk_inst_def,
     EVERY_MEM, label_external_def] >> metis_tac[LESS_LESS_EQ_TRANS]
QED

Theorem peak_copy_stage_branch_ops[local]:
  (floor <= n /\ n < reserved ==>
    peak_copy_stage floor reserved allowed pending [] F
      (emit_inst ASSIGN [src] [STRING #"%" (toString n)])) /\
  (co IN allowed ==>
    peak_copy_stage floor reserved allowed pending [] F (emit_inst JMP [Label co] [])) /\
  (ex IN allowed /\ bo IN allowed /\ get_label opnd = NONE ==>
    peak_copy_stage floor reserved allowed pending [] F
      (emit_inst JNZ [opnd; Label ex; Label bo] []))
Proof
  rpt conj_tac >> strip_tac >> irule peak_copy_stage_inst >>
  simp[get_successors_def, mk_inst_def, is_terminator_def, get_label_def] >>
  metis_tac[]
QED

Theorem peak_copy_stage_new_block[local]:
  lbl IN allowed /\ ~MEM lbl pending ==>
  peak_copy_stage floor reserved allowed pending [lbl] empty (new_block lbl)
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
  peak_copy_stage floor reserved allowed pending opened empty m ==>
  peak_copy_stage floor reserved allowed pending (lbl::opened) empty
    (comp_ignore_bind (new_block lbl) m)
Proof
  strip_tac >> simp[comp_ignore_bind_def] >>
  irule (SIMP_RULE bool_ss [APPEND]
    (Q.INST [`opened1` |-> `[lbl]`] peak_copy_stage_bind)) >>
  simp[peak_copy_stage_new_block]
QED

Theorem peak_copy_stage_end[local]:
  lbl IN allowed ==>
  peak_copy_stage floor reserved allowed [] [lbl] T
    (comp_bind (new_block lbl) (\_. comp_return ())) /\
  peak_copy_stage floor reserved allowed [] [lbl] T
    (comp_ignore_bind (new_block lbl) (comp_return ()))
Proof
  simp[comp_ignore_bind_def, peak_copy_stage_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `peak_copy_stage floor reserved allowed [] [lbl] T (new_block lbl)` by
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
      peak_copy_stage floor reserved allowed pending opened empty (f o')) ==>
  peak_copy_stage floor reserved allowed pending opened empty (comp_bind (emit_op ISZERO ops) f)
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
  co <> bo /\ co <> ex /\ bo <> ex /\ floor <= n /\ n < reserved /\
  (!d s. peak_copy_action (m d s)) ==>
  peak_copy_stage floor reserved {co; bo; ex} [] [co; bo; ex] T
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
  co <> bo /\ co <> ex /\ bo <> ex /\ a.cs_next_var <= n /\ n < p.cs_next_var /\
  (!d s. peak_copy_action (m d s)) ==>
  peak_copy_step a
    (SND (peak_typed_loop_body co bo ex (STRING #"%" (toString n)) len dst src ds ss m p))
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `SND (f p)` >>
  `peak_copy_stage a.cs_next_var p.cs_next_var {co; bo; ex} [] [co; bo; ex] T f` by
    (simp[Abbr `f`] >> irule peak_typed_loop_body_stage >> simp[]) >>
  qpat_x_assum `peak_copy_stage _ _ _ _ _ _ _`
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

Theorem peak_typed_copy_helper_steps:
  (!cenv dst src dtys stys doff soff st. compile_state_ok st ==>
    peak_copy_step st (SND (compile_typed_copy_fields cenv dst src dtys stys doff soff st))) /\
  (!cenv dst dty src sty n st. compile_state_ok st ==>
    peak_copy_step st (SND (compile_copy_sarray_typed cenv dst dty src sty n st))) /\
  (!cenv dst dty cap src sty st. compile_state_ok st ==>
    peak_copy_step st (SND (compile_copy_dynarray_typed cenv dst dty cap src sty st))) /\
  (!cenv dst src dfs sfs doff soff st. compile_state_ok st ==>
    peak_copy_step st (SND (compile_struct_typed_copy cenv dst src dfs sfs doff soff st)))
Proof
  mp_tac peak_typed_copy_family >> simp[peak_copy_action_def]
QED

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
     peak_copy_stage floor reserved allowed pending opened empty (f o')) ==>
  peak_copy_stage floor reserved allowed pending opened empty (comp_bind m f)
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
    peak_copy_stage floor (SUC n) {co; bo; ex} [] [co; bo; ex] T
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
  `peak_copy_stage a.cs_next_var (SUC a.cs_next_var) {co; bo; ex} [] [co; bo; ex] T (f co bo ex ctr)` by
    simp[Abbr `ctr`] >>
  `compile_state_ok p /\ a.cs_next_var <= p.cs_next_var /\ cs_extends a p` by
    metis_tac[peak_copy_open_def, peak_emit_step_def] >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `peak_copy_stage _ _ _ _ _ _ _`
    (qspec_then `p` mp_tac o REWRITE_RULE [peak_copy_stage_def]) >>
  `p.cs_next_var = SUC a.cs_next_var` by simp[Abbr `p`, ADD1] >>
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
  (!floor reserved allowed ex. ex IN allowed ==>
     peak_copy_stage floor reserved allowed [] [ex] T (close ex)) ==>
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

Theorem peak_slot_loop_expand[local]:
  (do loop <- begin_slot_loop prefix nwords;
      copy_body (FST loop);
      end_slot_loop loop
   od) =
  (do co <- fresh_label (prefix ++ "_cond");
      bo <- fresh_label (prefix ++ "_body");
      ex <- fresh_label (prefix ++ "_exit");
      c <- fresh_var;
      emit_inst ASSIGN [Lit 0w] [c];
      emit_inst JMP [Label co] [];
      new_block co;
      done <- (do lt <- emit_op LT [Var c; nwords]; emit_op ISZERO [lt] od);
      emit_inst JNZ [done; Label ex; Label bo] [];
      new_block bo;
      copy_body c;
      next <- emit_op ADD [Var c; Lit 1w];
      emit_inst ASSIGN [next] [c];
      emit_inst JMP [Label co] [];
      new_block ex;
      return ()
   od)
Proof
  simp[begin_slot_loop_def, end_slot_loop_def, comp_ignore_bind_def,
       comp_bind_assoc, fragFuelTheory.comp_bind_return]
QED

Theorem peak_slot_loop_copy_action[local]:
  (!c. peak_copy_action (copy_body c)) ==>
  peak_copy_action
    (do loop <- begin_slot_loop prefix nwords;
        copy_body (FST loop);
        end_slot_loop loop
     od)
Proof
  strip_tac >> rewrite_tac[peak_slot_loop_expand] >>
  ho_match_mp_tac peak_copy_scoped_loop_action >>
  simp[peak_copy_action_bind, peak_copy_stage_end] >>
  rpt gen_tac >> Cases_on `emit_op LT [Var c; nwords] a` >>
  simp[comp_bind_def, peak_copy_emit_op_var]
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

Theorem peak_copy_ptr_actions[simp]:
  peak_copy_action (compile_ptr_load ctor imm loc addr) /\
  peak_copy_action (compile_ptr_store ctor imm loc addr v)
Proof
  Cases_on `loc` >> simp[compile_ptr_load_def, compile_ptr_store_def] >>
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_imm_load_word_def, compile_imm_store_word_def, peak_copy_action_bind]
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

Theorem peak_store_slots_helper_steps:
  (!cenv src slot members mem_off slot_off transient st. compile_state_ok st ==>
    peak_copy_step st (SND (compile_store_slots_members cenv src slot members
      mem_off slot_off transient st))) /\
  (!cenv src slot elem nwords transient st. compile_state_ok st ==>
    peak_copy_step st (SND (compile_copy_elements_to_slots cenv src slot elem nwords transient st)))
Proof
  mp_tac peak_store_slots_copy_family >> simp[peak_copy_action_def]
QED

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

Triviality peak_extend_widened_loop_action[simp]:
  peak_copy_action (do loop <- begin_slot_loop "typed_elem_copy" len;
    peak_extend_stage_body ce sty elem src_data dst_data (FST loop);
    end_slot_loop loop od)
Proof
  irule peak_slot_loop_copy_action >> gen_tac >>
  simp[peak_extend_stage_body_def, peak_copy_action_bind, peak_typed_copy_family]
QED

Theorem peak_extend_widened_loop_step:
  compile_state_ok st /\
  begin_slot_loop "typed_elem_copy" len st = (slot_loop,body_st) /\
  emit_op MUL [Var (FST slot_loop);Lit (n2w (type_memory_bytes ce sty))]
    body_st = (src_off,after_src_off) /\
  emit_op MUL [Var (FST slot_loop);Lit (n2w (type_memory_bytes ce elem))]
    after_src_off = (dst_off,after_dst_off) /\
  emit_op ADD [src_data;src_off] after_dst_off = (src_elem,after_src_elem) /\
  emit_op ADD [dst_data;dst_off] after_src_elem = (dst_elem,before_copy) /\
  compile_store_memory_typed ce dst_elem elem src_elem sty before_copy = ((),after_copy) /\
  end_slot_loop slot_loop after_copy = ((),st') ==>
  peak_copy_step st st'
Proof
  strip_tac >>
  `peak_copy_action (do l <- begin_slot_loop "typed_elem_copy" len;
     peak_extend_stage_body ce sty elem src_data dst_data (FST l);
     end_slot_loop l od)` by simp[] >>
  qpat_x_assum `peak_copy_action _` mp_tac >>
  simp_tac bool_ss [peak_copy_action_def] >> disch_then (qspec_then `st` mp_tac) >>
  asm_simp_tac (srw_ss()) [peak_extend_stage_body_def, comp_bind_def,
                           comp_ignore_bind_def, LET_THM, pairTheory.pair_case_thm]
QED

Theorem peak_extend_stage_copy_action[local,simp]:
  peak_copy_action (peak_extend_stage_copy ce src sty elem total_op scratch)
Proof
  simp[peak_extend_stage_copy_def] >> IF_CASES_TAC >> simp[] >>
  ntac 4 (FIRST [irule peak_copy_action_bind, irule peak_copy_action_ignore_bind] >>
          simp[] >> rpt gen_tac) >> simp[]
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

Triviality peak_window_drop_open:
  DROP (SUC (LENGTH pre)) (pre ++ ([ai] ++ tail)) = tail
Proof
  `SUC (LENGTH pre) = LENGTH (pre ++ [ai])` by simp[] >>
  pop_assum (fn th => PURE_REWRITE_TAC [th,APPEND_ASSOC]) >>
  simp_tac bool_ss [rich_listTheory.DROP_LENGTH_APPEND]
QED

Theorem peak_scratch_same_layout[local]:
  peak_copy_step a1 b /\ n < a1.cs_next_var /\
  peak_single_append a a1 ai /\ peak_single_append b c ri /\
  b.cs_current_bb = a1.cs_current_bb /\
  ai.inst_opcode = DALLOCA /\ ai.inst_outputs = [STRING #"%" (toString n)] /\
  ri.inst_opcode = SETFMP /\ ri.inst_operands = [Var (STRING #"%" (toString n))] ==>
  ?bb. bb.bb_label = a.cs_current_bb /\ bb.bb_label = b.cs_current_bb /\
    EL (LENGTH a.cs_current_insts) bb.bb_instructions = ai /\
    EL (LENGTH b.cs_current_insts) bb.bb_instructions = ri /\
    added_insts a1 b =
      inl_restore_interior bb (LENGTH a.cs_current_insts) [] bb (LENGTH b.cs_current_insts) /\
    peak_restore_region a c bb (LENGTH a.cs_current_insts) [] bb (LENGTH b.cs_current_insts)
Proof
  strip_tac >>
  `cs_extends a1 b /\ compile_state_ok b` by fs[peak_copy_step_def, peak_emit_step_def] >>
  drule_all peak_copy_block_frame >> simp[] >> strip_tac >>
  drule_all peak_copy_preserves_scratch >> strip_tac >>
  `EVERY (\i. ~MEM i.inst_opcode [JMP; JNZ; DJMP]) (added_insts a1 b)` by
    fs[peak_copy_step_def, DROP_LENGTH_APPEND] >>
  qexists_tac `<| bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts |>` >>
  fs[peak_single_append_def, peak_restore_region_def] >>
  conj_tac >- simp[EL_APPEND_EQN, GSYM APPEND_ASSOC] >>
  conj_tac >- simp[EL_APPEND_EQN] >>
  conj_tac
  >- (qpat_assum `b.cs_current_insts = _` (PURE_ONCE_REWRITE_TAC o single) >>
      qabbrev_tac `middle = added_insts a1 b` >>
      `LENGTH a.cs_current_insts + (LENGTH middle + 1) - SUC (LENGTH a.cs_current_insts) =
        LENGTH middle` by decide_tac >>
      simp[inl_restore_interior_def] >>
      simp_tac bool_ss [GSYM APPEND_ASSOC, peak_window_drop_open, rich_listTheory.TAKE_LENGTH_APPEND]) >>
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

Theorem peak_window_targets_branch_free:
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
    EL (LENGTH a.cs_current_insts) b0.bb_instructions = ai /\
    EL (LENGTH b.cs_current_insts) bk.bb_instructions = ri /\
    added_insts a1 b =
      inl_restore_interior b0 (LENGTH a.cs_current_insts) mids bk (LENGTH b.cs_current_insts) /\
    peak_restore_region a c b0 (LENGTH a.cs_current_insts) mids bk (LENGTH b.cs_current_insts)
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
  qexistsl_tac [`b0`, `mids`, `bk`] >> simp[peak_restore_region_def] >>
  conj_tac >- simp[EL_APPEND_EQN, GSYM APPEND_ASSOC] >>
  conj_tac >- simp[EL_APPEND_EQN] >>
  conj_tac
  >- (`b0 <> bk` by metis_tac[] >>
      simp[inl_restore_interior_def, rich_listTheory.TAKE_LENGTH_APPEND] >>
      simp_tac bool_ss [GSYM APPEND_ASSOC, peak_window_drop_open]) >>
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
    EL (LENGTH a.cs_current_insts) b0.bb_instructions = ai /\
    EL (LENGTH b.cs_current_insts) bk.bb_instructions = ri /\
    added_insts a1 b =
      inl_restore_interior b0 (LENGTH a.cs_current_insts) mids bk (LENGTH b.cs_current_insts) /\
    peak_restore_region a c b0 (LENGTH a.cs_current_insts) mids bk (LENGTH b.cs_current_insts)
Proof
  strip_tac >> Cases_on `b.cs_current_bb = a1.cs_current_bb`
  >- metis_tac[peak_scratch_same_layout] >>
  `EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a1.cs_next_label)
    (extend_window_targets i)) (state_insts a1)` by
    metis_tac[peak_window_target_guard, NOT_IN_EMPTY] >>
  `compile_state_ok a1 /\ a.cs_next_label <= a1.cs_next_label` by fs[peak_emit_step_def] >>
  metis_tac[peak_scratch_cross_layout]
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

Theorem peak_copy_action_result:
  peak_copy_action m /\ compile_state_ok a /\ m a = (x,b) ==>
  peak_copy_step a b /\ compile_state_ok b
Proof
  simp[peak_copy_action_def] >> metis_tac[peak_copy_step_def, peak_emit_step_def, pairTheory.SND]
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

Theorem peak_single_append_added_insts[local]:
  peak_single_append a b i ==> added_insts a b = [i]
Proof
  rw[peak_single_append_def, added_insts_def, state_insts_def, all_blocks_def] >>
  ONCE_REWRITE_TAC[APPEND_ASSOC] >>
  simp_tac bool_ss [GSYM LENGTH_APPEND, DROP_LENGTH_APPEND]
QED

Theorem peak_extend_run_boundaries_with_var_bounds[local]:
  compile_state_ok st /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') ==>
  ?src raised len read_len bytes scaled total before_alloc after_alloc before_restore scratch.
    unwrap_value ce vv st = (src,raised) /\
    emit_op MLOAD [src] raised = (len,read_len) /\
    emit_op MUL [len; Lit (n2w (type_memory_bytes ce elem))] read_len =
      (bytes,scaled) /\
    emit_op ADD [Lit 32w; bytes] scaled = (total,before_alloc) /\
    st.cs_next_var <= before_alloc.cs_next_var /\
    before_alloc.cs_next_var < st'.cs_next_var /\
    before_alloc.cs_next_var < after_alloc.cs_next_var /\
    before_restore.cs_next_var = st'.cs_next_var /\
    peak_copy_step st before_alloc /\
    peak_copy_step after_alloc before_restore /\
    compile_alloc_dynamic total before_alloc = (scratch,after_alloc) /\
    (do peak_extend_stage_copy ce src sty elem total scratch;
        peak_extend_finish_copy ce dst loc elem cap scratch od) after_alloc =
      ((),before_restore) /\
    emit_void SETFMP [scratch] before_restore = ((),st') /\
    added_insts st st' = added_insts st before_alloc ++
      [mk_inst before_alloc.cs_next_id DALLOCA [total]
        [STRING #"%" (toString before_alloc.cs_next_var)]] ++
      added_insts after_alloc before_restore ++
      [mk_inst before_restore.cs_next_id SETFMP
        [Var (STRING #"%" (toString before_alloc.cs_next_var))] []]
Proof
  strip_tac >>
  qabbrev_tac `prologue = do src <- unwrap_value ce vv;
                            size <- peak_extend_size ce elem src;
                            return (size,src) od` >>
  Cases_on `prologue st` >> rename1 `prologue st = (ts,before_alloc)` >>
  PairCases_on `ts` >>
  `peak_copy_action prologue` by simp[Abbr `prologue`] >>
  drule_all_then strip_assume_tac peak_copy_action_result >>
  Cases_on `compile_alloc_dynamic ts0 before_alloc` >>
  rename1 `compile_alloc_dynamic ts0 before_alloc = (scratch,after_alloc)` >>
  drule_all_then strip_assume_tac peak_alloc_append >>
  `compile_state_ok after_alloc` by fs[peak_emit_step_def] >>
  qabbrev_tac `copy = do peak_extend_stage_copy ce ts1 sty elem ts0 scratch;
                        peak_extend_finish_copy ce dst loc elem cap scratch od` >>
  `peak_copy_action copy` by simp[Abbr `copy`, peak_copy_action_ignore_bind] >>
  Cases_on `copy after_alloc` >> rename1 `copy after_alloc = (_,before_restore)` >>
  drule_all_then strip_assume_tac peak_copy_action_result >>
  `emit_void SETFMP [scratch] before_restore = ((),st')` by
    gvs[Abbr `prologue`, Abbr `copy`, peak_extend_array_split,
        comp_bind_def, comp_ignore_bind_def] >>
  drule_all_then strip_assume_tac peak_restore_append >>
  `added_insts st st' = added_insts st before_alloc ++
    added_insts before_alloc after_alloc ++ added_insts after_alloc before_restore ++
    added_insts before_restore st'` by
    (fs[peak_copy_step_def, peak_emit_step_def] >>
     `cs_extends st after_alloc` by metis_tac[cs_extends_trans] >>
     `cs_extends st before_restore` by metis_tac[cs_extends_trans] >>
     map_every (fn states =>
       mp_tac (Q.SPECL states (Q.GENL [`a`, `b`, `c`]
         compilerInstructionSuffixTheory.added_insts_append)))
       [[`st`, `before_restore`, `st'`], [`st`, `after_alloc`, `before_restore`],
        [`st`, `before_alloc`, `after_alloc`]] >>
     asm_rewrite_tac[] >> rpt strip_tac >>
     asm_rewrite_tac[GSYM APPEND_ASSOC]) >>
  `before_restore.cs_next_var = st'.cs_next_var` by
    gvs[emit_void_def, comp_bind_def, fresh_id_def, emit_def] >>
  `st.cs_next_var <= before_alloc.cs_next_var /\ before_alloc.cs_next_var < st'.cs_next_var`
    by (fs[peak_copy_step_def] >> decide_tac) >>
  qpat_x_assum `prologue st = _` mp_tac >>
  simp[Abbr `prologue`, peak_extend_size_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  imp_res_tac peak_single_append_added_insts >> fs[Abbr `copy`]
QED

Theorem peak_extend_run_boundaries:
  compile_state_ok st /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') ==>
  ?src raised len read_len bytes scaled total before_alloc after_alloc before_restore.
    unwrap_value ce vv st = (src,raised) /\
    emit_op MLOAD [src] raised = (len,read_len) /\
    emit_op MUL [len; Lit (n2w (type_memory_bytes ce elem))] read_len =
      (bytes,scaled) /\
    emit_op ADD [Lit 32w; bytes] scaled = (total,before_alloc) /\
    peak_copy_step st before_alloc /\
    peak_copy_step after_alloc before_restore /\
    added_insts st st' = added_insts st before_alloc ++
      [mk_inst before_alloc.cs_next_id DALLOCA [total]
        [STRING #"%" (toString before_alloc.cs_next_var)]] ++
      added_insts after_alloc before_restore ++
      [mk_inst before_restore.cs_next_id SETFMP
        [Var (STRING #"%" (toString before_alloc.cs_next_var))] []]
Proof
  metis_tac[peak_extend_run_boundaries_with_var_bounds]
QED

Theorem peak_extend_ordered_window:
  compile_state_ok st /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
    (extend_window_targets i)) (state_insts st) ==>
  ?b0 a mids bk r prefix.
    peak_restore_region st st' b0 a mids bk r /\
    added_insts st st' = prefix ++ [EL a b0.bb_instructions] ++
      inl_restore_interior b0 a mids bk r ++ [EL r bk.bb_instructions] /\
    peak_new_position st st' b0 a /\
    (!bb j. peak_new_position st st' bb j /\
      (EL j bb.bb_instructions).inst_opcode = SETFMP ==> bb = bk /\ j = r)
Proof
  strip_tac >>
  drule_all_then strip_assume_tac peak_extend_run_boundaries_with_var_bounds >>
  `compile_state_ok before_alloc /\ compile_state_ok before_restore` by
    fs[peak_copy_step_def, peak_emit_step_def] >>
  drule_all_then strip_assume_tac peak_alloc_append >>
  drule_all_then strip_assume_tac peak_restore_append >>
  `EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future before_alloc.cs_next_label)
      (extend_window_targets i)) (state_insts before_alloc)` by
    metis_tac[peak_copy_step_def, peak_window_target_guard, NOT_IN_EMPTY] >>
  rename1 `compile_alloc_dynamic alloc_size before_alloc = _` >>
  mp_tac (Q.INST [`a` |-> `before_alloc`, `a1` |-> `after_alloc`,
    `b` |-> `before_restore`, `c` |-> `st'`,
    `n` |-> `before_alloc.cs_next_var`,
    `ai` |-> `mk_inst before_alloc.cs_next_id DALLOCA [alloc_size]
      [STRING #"%" (toString before_alloc.cs_next_var)]`,
    `ri` |-> `mk_inst before_restore.cs_next_id SETFMP [scratch] []`]
    peak_scratch_layout) >>
  impl_tac >- simp[mk_inst_def] >>
  disch_then (qx_choosel_then [`b0`,`mids`,`bk`] strip_assume_tac) >>
  `cs_extends st before_alloc /\ cs_extends before_alloc st' /\
   compile_state_ok st' /\ st.cs_next_label <= before_alloc.cs_next_label` by
    (fs[peak_copy_step_def, peak_emit_step_def] >> metis_tac[cs_extends_trans]) >>
  `MEM b0 (all_blocks st') /\ MEM bk (all_blocks st') /\
   LENGTH before_alloc.cs_current_insts < LENGTH b0.bb_instructions` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  `~MEM b0 before_alloc.cs_blocks` by
    (fs[compile_state_ok_def, MEM_MAP] >> metis_tac[]) >>
  qexistsl_tac [`b0`,`LENGTH before_alloc.cs_current_insts`,`mids`,`bk`,
    `LENGTH before_restore.cs_current_insts`,`added_insts st before_alloc`] >>
  simp[] >> conj_tac >- metis_tac[peak_restore_region_weaken_input] >>
  conj_tac >- (irule peak_new_position_lift_later >> simp[] >>
    qexists_tac `before_alloc` >> simp[] >> irule peak_new_position_intro >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `peak_new_position before_alloc st' bb j` by
    (CCONTR_TAC >> drule_all peak_new_position_split >> strip_tac >>
     drule_all peak_copy_no_critical_position >> fs[]) >>
  mp_tac (Q.INST [`a` |-> `before_alloc`, `a1` |-> `after_alloc`,
    `b` |-> `before_restore`, `c` |-> `st'`,
    `ai` |-> `mk_inst before_alloc.cs_next_id DALLOCA [alloc_size]
      [STRING #"%" (toString before_alloc.cs_next_var)]`,
    `ri` |-> `mk_inst before_restore.cs_next_id SETFMP [scratch] []`]
    peak_scratch_positions) >> simp[mk_inst_def] >>
  disch_then strip_assume_tac >>
  metis_tac[peak_new_position_data, peak_blocks_same_label]
QED

Theorem peak_copy_output_interval:
  peak_copy_step st st' /\ MEM i (added_insts st st') /\ MEM v i.inst_outputs ==>
  ~not_fresh_at st v /\ not_fresh_at st' v
Proof
  simp[peak_copy_step_def, EVERY_MEM, not_fresh_at_def] >> strip_tac >>
  `?n. st.cs_next_var <= n /\ n < st'.cs_next_var /\ v = STRING #"%" (toString n)`
    by metis_tac[] >>
  gvs[ASCIInumbersTheory.toString_inj] >> decide_tac
QED

Theorem peak_unwrap_copy_step:
  compile_state_ok st /\ unwrap_value ce vv st = (src,sa) ==> peak_copy_step st sa
Proof
  metis_tac[peak_unwrap_copy_action, peak_copy_action_result]
QED

Triviality peak_extend_finish_slice:
  fn_has_code st st' fn /\ compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  unwrap_value ce vv st = (src,sa) /\ stage_extend_source ce src sty elem sa = (scratch,sf) ==>
  ?before_restore. peak_extend_finish_copy ce dst loc elem cap scratch sf = ((),before_restore) /\
    emit_void SETFMP [scratch] before_restore = ((),st')
Proof
  strip_tac >>
  drule_all_then strip_assume_tac extend_array_code_cuts >> gvs[] >>
  rename1 `compile_ptr_load _ _ loc dst staged_end = (dst_len,after_dst_len)` >>
  `peak_extend_finish_copy ce dst loc elem cap scratch staged_end = ((),after_store)` by
    (Cases_on `loc` >> gvs[peak_extend_finish_copy_def, comp_bind_def,
      comp_ignore_bind_def, LET_THM, pairTheory.UNCURRY]) >>
  qexists_tac `after_store` >> asm_rewrite_tac[]
QED

Theorem peak_extend_stage_boundary_steps:
  compile_state_ok st /\ compile_state_ok sf /\ fn_has_code st st' fn /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  unwrap_value ce vv st = (src,sa) /\ stage_extend_source ce src sty elem sa = (scratch,sf) ==>
  ?before_restore. peak_copy_step st sa /\ peak_copy_step sf before_restore /\
    emit_void SETFMP [scratch] before_restore = ((),st')
Proof
  strip_tac >> drule_all_then strip_assume_tac peak_extend_finish_slice >>
  metis_tac[peak_unwrap_copy_step, peak_extend_finish_copy_action, peak_copy_action_result]
QED

Theorem peak_extend_finisher_names:
  fn_has_code st st' fn /\ compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  unwrap_value ce vv st = (src,sa) /\ stage_extend_source ce src sty elem sa = (scratch,sf) /\
  shape_state sf /\ shape_fresh_names VP sf /\ cenv_shape_mode_ok VP F sf ce /\
  plain_operand VP sf dst /\ plain_operand VP sf scratch ==>
  cs_extends sf st' /\ sf.cs_next_var <= st'.cs_next_var /\
  EVERY (shape_inst_names VP) (added_insts sf st')
Proof
  strip_tac >> drule_all_then strip_assume_tac peak_extend_finish_slice >>
  rename1 `emit_void SETFMP [scratch] before_restore = ((),st')` >>
  mp_tac (Q.INST [`st'` |-> `before_restore`,`st` |-> `sf`,`x` |-> `()`,
       `staged` |-> `scratch`] (SPEC_ALL (REWRITE_RULE [shape_mode_step_def] extend_finish_shape_mode))) >>
  asm_simp_tac bool_ss [GSYM (SIMP_RULE bool_ss [LET_THM] peak_extend_finish_copy_def),
    shape_mode_extends_def] >>
  strip_tac >> drule compilerInstructionSuffixTheory.added_insts_emit_void >> strip_tac >>
  fs[ci_mono_def] >> drule_all compilerInstructionSuffixTheory.added_insts_append >>
  strip_tac >> simp[EVERY_APPEND, shape_inst_names_def, mk_inst_def] >>
  Cases_on `scratch` >> fs[plain_operand_def] >> metis_tac[cs_extends_trans, LESS_EQ_TRANS]
QED

Triviality peak_single_append_has_code:
  peak_single_append a b i /\ fn_has_code a b fn ==>
  ?bb. lookup_block a.cs_current_bb fn.fn_blocks = SOME bb /\
       get_instruction bb (LENGTH a.cs_current_insts) = SOME i
Proof
  strip_tac >> fs[peak_single_append_def, fn_has_code_def, IS_PREFIX_APPEND] >>
  qexists_tac `bb` >> gvs[get_instruction_def, EL_APPEND_EQN]
QED

Theorem peak_extend_run_code_endpoints:
  compile_state_ok st /\ compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  fn_has_code st st' fn ==>
  ?src raised open_bb a close_bb r.
    unwrap_value ce vv st = (src,raised) /\
    lookup_block raised.cs_current_bb fn.fn_blocks = SOME open_bb /\
    lookup_block st'.cs_current_bb fn.fn_blocks = SOME close_bb /\
    a < LENGTH open_bb.bb_instructions /\ r < LENGTH close_bb.bb_instructions /\
    (EL a open_bb.bb_instructions).inst_opcode = DALLOCA /\
    (EL r close_bb.bb_instructions).inst_opcode = SETFMP /\
    MEM (EL a open_bb.bb_instructions) (added_insts st st') /\
    MEM (EL r close_bb.bb_instructions) (added_insts st st')
Proof
  strip_tac >> drule_all_then strip_assume_tac peak_extend_run_boundaries_with_var_bounds >>
  `compile_state_ok before_alloc /\ compile_state_ok before_restore` by
    fs[peak_copy_step_def, peak_emit_step_def] >>
  drule_all_then strip_assume_tac peak_alloc_append >>
  drule_all_then strip_assume_tac peak_restore_append >>
  `cs_extends st before_alloc /\ cs_extends before_alloc after_alloc /\
   cs_extends after_alloc before_restore /\ cs_extends before_restore st'` by
    fs[peak_copy_step_def, peak_emit_step_def] >>
  `fn_has_code before_alloc after_alloc fn /\ fn_has_code before_restore st' fn` by
    metis_tac[fn_has_code_split, fn_has_code_mid, cs_extends_trans] >>
  qpat_assum `peak_single_append before_alloc after_alloc _` (fn append =>
    qpat_assum `fn_has_code before_alloc after_alloc fn`
      (strip_assume_tac o MATCH_MP peak_single_append_has_code o CONJ append)) >>
  qpat_assum `peak_single_append before_restore st' _` (fn append =>
    qpat_assum `fn_has_code before_restore st' fn`
      (strip_assume_tac o MATCH_MP peak_single_append_has_code o CONJ append)) >>
  rename1 `lookup_block before_alloc.cs_current_bb fn.fn_blocks = SOME open_bb` >>
  rename1 `lookup_block before_restore.cs_current_bb fn.fn_blocks = SOME close_bb` >>
  imp_res_tac emit_op_same_blocks >> fs[same_blocks_def, peak_single_append_def] >>
  qexistsl_tac [`LENGTH before_alloc.cs_current_insts`, `LENGTH before_restore.cs_current_insts`] >>
  gvs[get_instruction_def, mk_inst_def, MEM_APPEND]
QED

Overload allocated_operand[local] =
  ``\st op. !v. op = Var v ==> not_fresh_at st v``

Overload allocated_names_action[local] =
  ``\P m Q. !a x b. P a /\ m a = (x,b) ==>
    ci_mono a b /\ EVERY (shape_inst_names (not_fresh_at b)) (added_insts a b) /\ Q x b``

Theorem allocated_operand_mono[local]:
  ci_mono a b /\ allocated_operand a op ==> allocated_operand b op
Proof
  rw[ci_mono_def] >> metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]
QED

Theorem allocated_names_append[local]:
  ci_mono a b /\ ci_mono b c /\
  EVERY (shape_inst_names (not_fresh_at b)) (added_insts a b) /\
  EVERY (shape_inst_names (not_fresh_at c)) (added_insts b c) ==>
  ci_mono a c /\ EVERY (shape_inst_names (not_fresh_at c)) (added_insts a c)
Proof
  strip_tac >> conj_tac
  >- (fs[ci_mono_def] >> metis_tac[cs_extends_trans, LESS_EQ_TRANS]) >>
  `cs_extends a b /\ cs_extends b c` by fs[ci_mono_def] >>
  drule_all_then SUBST1_TAC compilerInstructionSuffixTheory.added_insts_append >>
  fs[EVERY_MEM, shape_inst_names_def, ci_mono_def] >>
  metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]
QED

Theorem allocated_names_bind[local]:
  (?Q. allocated_names_action P m Q /\ (!x. allocated_names_action (Q x) (f x) R)) ==>
  allocated_names_action P (comp_bind m f) R
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `m a` >> fs[comp_bind_def] >> rename1 `m a = (v,c)` >> strip_tac >>
  `ci_mono a c /\ EVERY (shape_inst_names (not_fresh_at c)) (added_insts a c) /\ Q v c`
    by metis_tac[] >>
  `ci_mono c b /\ EVERY (shape_inst_names (not_fresh_at b)) (added_insts c b) /\ R x b`
    by metis_tac[] >>
  simp[] >> conj_tac
  >- (fs[ci_mono_def] >> metis_tac[cs_extends_trans, LESS_EQ_TRANS]) >>
  metis_tac[allocated_names_append]
QED

Theorem allocated_names_emit_op[local]:
  allocated_names_action (\a. EVERY (allocated_operand a) ops) (emit_op opc ops)
    (\op a. allocated_operand a op)
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_op >>
  drule_then assume_tac emit_op_safe_operand >>
  fs[safe_operand_def, shape_inst_names_def, mk_inst_def, EVERY_MEM] >>
  metis_tac[allocated_operand_mono]
QED

Theorem allocated_names_emit_inst[local]:
  allocated_names_action
    (\a. EVERY (allocated_operand a) ops /\ EVERY (not_fresh_at a) outs)
    (emit_inst opc ops outs) (\_ _. T)
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_inst >>
  fs[shape_inst_names_def, mk_inst_def, EVERY_MEM, ci_mono_def] >>
  metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]
QED

Theorem allocated_names_emit_void[local]:
  allocated_names_action (\a. EVERY (allocated_operand a) ops) (emit_void opc ops)
    (\_ _. T)
Proof
  rewrite_tac[peak_copy_emit_void_alt] >>
  mp_tac (Q.INST [`outs` |-> `[]`] allocated_names_emit_inst) >> simp[]
QED

Theorem allocated_names_emit_op_from[local]:
  (!a. P a ==> EVERY (allocated_operand a) ops) ==>
  allocated_names_action P (emit_op opc ops) (\op a. allocated_operand a op)
Proof
  rpt strip_tac >> metis_tac[allocated_names_emit_op]
QED

Theorem allocated_names_imm_load_word[local]:
  allocated_names_action
    (\a. allocated_operand a off /\ (!p. imm = SOME p ==> allocated_operand a p))
    (compile_imm_load_word ctor imm off) (\op a. allocated_operand a op)
Proof
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_imm_load_word_def] >>
  rpt (ho_match_mp_tac allocated_names_bind >>
       qexists_tac `\op a. allocated_operand a op` >> rpt conj_tac >> rpt gen_tac) >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  drule_at (Pat `emit_op _ _ _ = _`) allocated_names_emit_op >> gvs[]
QED

Theorem allocated_names_bind_frame[local]:
  (?Q. allocated_names_action P m Q /\
    (!a b. P a /\ ci_mono a b ==> P b) /\
    (!x. allocated_names_action (\a. P a /\ Q x a) (f x) R)) ==>
  allocated_names_action P (comp_bind m f) R
Proof
  strip_tac >> ho_match_mp_tac allocated_names_bind >>
  qexists_tac `\x a. P a /\ Q x a` >> simp[] >> metis_tac[]
QED

Theorem allocated_names_buffer[local]:
  allocated_names_action (K T) (compile_alloc_buffer n)
    (\buf a. allocated_operand a buf.buf_operand)
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_allocate >>
  drule_then assume_tac alloc_buffer_safe_operand >>
  fs[safe_operand_def, shape_inst_names_def, mk_inst_def]
QED

Theorem allocated_names_ptr_load[local]:
  allocated_names_action
    (\a. allocated_operand a ptr_op /\ (!p. imm = SOME p ==> allocated_operand a p))
    (compile_ptr_load ctor imm loc ptr_op) (\op a. allocated_operand a op)
Proof
  Cases_on `loc` >> rewrite_tac[compile_ptr_load_def] >>
  FIRST [MATCH_ACCEPT_TAC allocated_names_imm_load_word,
         rpt gen_tac >> disch_then strip_assume_tac >>
         drule_at (Pat `emit_op _ _ _ = _`) allocated_names_emit_op >> gvs[]]
QED

Theorem allocated_names_offset[local]:
  allocated_names_action (\a. allocated_operand a op) (compile_lit_byte_offset op off)
    (\p a. allocated_operand a p)
Proof
  Cases_on `off = 0` >> Cases_on `op` >>
  simp[compile_lit_byte_offset_def, comp_return_def, ci_mono_refl, added_insts_def] >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  drule_at (Pat `emit_op _ _ _ = _`) allocated_names_emit_op >> gvs[added_insts_def]
QED

Theorem allocated_names_imm_copy[local]:
  !n off. allocated_names_action
    (\a. allocated_operand a src /\ allocated_operand a dst /\
         (!p. imm = SOME p ==> allocated_operand a p))
    (compile_imm_copy_to_memory ctor imm src dst n off)
    (\_ _. T)
Proof
  Induct
  >- simp[compile_imm_copy_to_memory_def, comp_return_def, ci_mono_refl, added_insts_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_imm_copy_to_memory _ _ _ _ (SUC _) _ _ = _` mp_tac >>
  simp[compile_imm_copy_to_memory_def, comp_bind_def, comp_ignore_bind_def] >>
  Cases_on `compile_lit_byte_offset src off a` >>
  rename1 `compile_lit_byte_offset src off a = (src_off,b1)` >>
  Cases_on `compile_lit_byte_offset dst off b1` >>
  rename1 `compile_lit_byte_offset dst off b1 = (dst_off,b2)` >>
  Cases_on `compile_imm_load_word ctor imm src_off b2` >>
  rename1 `compile_imm_load_word ctor imm src_off b2 = (data,b3)` >>
  Cases_on `emit_void MSTORE [dst_off; data] b3` >>
  rename1 `emit_void MSTORE [dst_off; data] b3 = (ignored,b4)` >>
  fs[] >> strip_tac >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`op` |-> `src`] allocated_names_offset)) >>
  strip_tac >>
  `allocated_operand b1 dst` by metis_tac[allocated_operand_mono] >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`op` |-> `dst`] allocated_names_offset)) >>
  strip_tac >>
  `allocated_operand b2 src_off /\
    (!p. imm = SOME p ==> allocated_operand b2 p)`
    by metis_tac[allocated_operand_mono] >>
  drule_at (Pat `compile_imm_load_word _ _ _ _ = _`) allocated_names_imm_load_word >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  `allocated_operand b3 dst_off` by metis_tac[allocated_operand_mono] >>
  drule_at (Pat `emit_void _ _ _ = _`) allocated_names_emit_void >>
  asm_simp_tac bool_ss [EVERY_DEF] >> strip_tac >>
  `allocated_operand b4 src /\ allocated_operand b4 dst /\
    (!p. imm = SOME p ==> allocated_operand b4 p)`
    by metis_tac[allocated_operand_mono] >>
  qpat_x_assum `!off a b. _` (qspecl_then [`off + 32`, `b4`, `b`] mp_tac) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  `ci_mono b3 b /\ EVERY (shape_inst_names (not_fresh_at b)) (added_insts b3 b)`
    by (irule allocated_names_append >> qexists_tac `b4` >> asm_rewrite_tac[]) >>
  `ci_mono b2 b /\ EVERY (shape_inst_names (not_fresh_at b)) (added_insts b2 b)`
    by (irule allocated_names_append >> qexists_tac `b3` >> asm_rewrite_tac[]) >>
  `ci_mono b1 b /\ EVERY (shape_inst_names (not_fresh_at b)) (added_insts b1 b)`
    by (irule allocated_names_append >> qexists_tac `b2` >> asm_rewrite_tac[]) >>
  irule allocated_names_append >> qexists_tac `b1` >> asm_rewrite_tac[]
QED

Theorem allocated_names_fresh_label[local]:
  allocated_names_action (K T) (fresh_label tag) (\_ _. T)
Proof
  rpt strip_tac >> drule compilerInstructionSuffixTheory.added_insts_fresh_label >> simp[]
QED

Theorem allocated_names_new_block[local]:
  allocated_names_action (K T) (new_block lbl) (\_ _. T)
Proof
  rpt strip_tac >> drule compilerInstructionSuffixTheory.added_insts_new_block >> simp[]
QED

Theorem allocated_names_fresh_var[local]:
  allocated_names_action (K T) fresh_var (\v a. allocated_operand a (Var v))
Proof
  rpt strip_tac >>
  drule_then assume_tac fresh_var_safe_operand >>
  `ci_mono a b` by (mp_tac (Q.SPEC `a` ci_mono_fresh_var) >> simp[]) >>
  simp[]
  >- (gvs[fresh_var_def, added_insts_def, state_insts_def, all_blocks_def] >>
      rewrite_tac[GSYM LENGTH_APPEND, DROP_LENGTH_NIL, EVERY_DEF]) >>
  fs[safe_operand_def]
QED

Theorem allocated_names_scaled_offset[local]:
  allocated_names_action
    (\a. allocated_operand a src /\ allocated_operand a ix)
    (if scale = 1 then emit_op ADD [src; ix]
     else do scaled <- emit_op MUL [ix; Lit (n2w scale)]; emit_op ADD [src; scaled] od)
    (\op a. allocated_operand a op)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `scale = 1`
  >- (fs[] >> drule_at (Pat `emit_op _ _ _ = _`) allocated_names_emit_op >> simp[]) >>
  fs[comp_bind_def] >>
  Cases_on `emit_op MUL [ix; Lit (n2w scale)] a` >>
  rename1 `emit_op MUL [ix; Lit (n2w scale)] a = (scaled,mid)` >>
  fs[] >>
  `ci_mono a mid /\ EVERY (shape_inst_names (not_fresh_at mid)) (added_insts a mid) /\
    allocated_operand mid scaled` by
     (mp_tac (Q.INST [`opc` |-> `MUL`, `ops` |-> `[ix; Lit (n2w scale)]`]
                       allocated_names_emit_op) >>
      disch_then (qspecl_then [`a`,`scaled`,`mid`] mp_tac) >> simp[]) >>
  `allocated_operand mid src` by metis_tac[allocated_operand_mono] >>
  `ci_mono mid b /\ EVERY (shape_inst_names (not_fresh_at b)) (added_insts mid b) /\
    allocated_operand b x` by
     (mp_tac (Q.INST [`opc` |-> `ADD`, `ops` |-> `[src; scaled]`]
                       allocated_names_emit_op) >>
      disch_then (qspecl_then [`mid`,`x`,`b`] mp_tac) >> simp[]) >>
  asm_simp_tac bool_ss [] >> irule allocated_names_append >>
  qexists_tac `mid` >> asm_rewrite_tac[]
QED

val allocated_names_bind_no_result = SIMP_RULE bool_ss []
  (Q.INST [`R` |-> `\_ _. T`] allocated_names_bind_frame);

val allocated_names_bind_operand = SIMP_RULE bool_ss []
  (Q.INST [`R` |-> `\op a. allocated_operand a op`]
    (INST_TYPE [beta |-> ``:operand``] allocated_names_bind_frame));

fun allocated_names_chain_tac bind_rule extra =
  ho_match_mp_tac bind_rule >>
       FIRST [qexists_tac `\z a. allocated_operand a (Var z)` >>
              conj_tac >- (rpt gen_tac >> disch_then (strip_assume_tac o SIMP_RULE bool_ss []) >>
                            drule_at (Pat `fresh_var _ = _`) allocated_names_fresh_var >> simp[]),
              qexists_tac `\p a. allocated_operand a p` >>
              conj_tac >- (FIRST [ho_match_mp_tac allocated_names_emit_op_from,
                                   rpt gen_tac >> disch_then (strip_assume_tac o SIMP_RULE bool_ss []) >>
                                   drule_at (Pat `(if _ then _ else _) _ = _`)
                                     allocated_names_scaled_offset] >>
                            asm_simp_tac bool_ss [EVERY_DEF, operand_distinct, operand_11, combinTheory.K_THM]),
              extra,
              qexists_tac `\_ _. T` >>
              conj_tac >- (rpt gen_tac >> disch_then (strip_assume_tac o SIMP_RULE bool_ss []) >>
                            FIRST [drule_at (Pat `emit_inst _ _ _ _ = _`) allocated_names_emit_inst,
                                   drule_at (Pat `emit_void _ _ _ = _`) allocated_names_emit_void,
                                   drule_at (Pat `fresh_label _ _ = _`) allocated_names_fresh_label,
                                   drule_at (Pat `new_block _ _ = _`) allocated_names_new_block] >>
                            asm_simp_tac bool_ss [EVERY_DEF, operand_distinct, operand_11, combinTheory.K_THM])] >>
       conj_tac >- (simp_tac bool_ss [] >> metis_tac[allocated_operand_mono]) >>
       gen_tac;

Theorem allocated_names_loop[local]:
  loc IN {LocStorage; LocTransient} ==>
  allocated_names_action
    (\a. allocated_operand a src /\ allocated_operand a dst)
    (compile_word_copy_loop src dst words loc LocMemory F) (\_ _. T)
Proof
  strip_tac >>
  `loc = LocStorage \/ loc = LocTransient` by fs[] >>
  pop_assum strip_assume_tac >>
  rewrite_tac[compile_word_copy_loop_def, compile_word_copy_loop_op_def,
              compile_word_copy_loop_base_def, LET_THM, comp_ignore_bind_def,
              compile_ptr_store_def] >> BETA_TAC >>
  asm_rewrite_tac[compile_ptr_load_def] >>
  ntac 3 (allocated_names_chain_tac allocated_names_bind_no_result NO_TAC) >>
  ntac 3 (allocated_names_chain_tac allocated_names_bind_no_result NO_TAC) >>
  ntac 3 (allocated_names_chain_tac allocated_names_bind_no_result NO_TAC) >>
  ntac 3 (allocated_names_chain_tac allocated_names_bind_no_result NO_TAC) >>
  ntac 3 (allocated_names_chain_tac allocated_names_bind_no_result NO_TAC) >>
  ntac 2 (allocated_names_chain_tac allocated_names_bind_no_result NO_TAC) >>
  rpt gen_tac >> disch_then (strip_assume_tac o SIMP_RULE bool_ss []) >> drule_at (Pat `new_block _ _ = _`) allocated_names_new_block >> simp[]
QED

fun allocated_names_word_loop_tac goal =
  (qexists_tac `\_ _. T` >> conj_tac
   >- (rpt gen_tac >> disch_then (strip_assume_tac o SIMP_RULE bool_ss []) >>
       drule_at (Pat `compile_word_copy_loop _ _ _ _ _ _ _ = _`) allocated_names_loop >>
       asm_simp_tac bool_ss [IN_INSERT, NOT_IN_EMPTY])) goal;

fun allocated_names_copy_leaf_tac goal =
  (FIRST [
    qexists_tac `\buf a. allocated_operand a buf.buf_operand` >> conj_tac
    >- (rpt gen_tac >> disch_then (strip_assume_tac o SIMP_RULE bool_ss []) >>
        drule_at (Pat `compile_alloc_buffer _ _ = _`) allocated_names_buffer >> simp[]),
    qexists_tac `\_ _. T` >> conj_tac
    >- (rpt gen_tac >> disch_then (strip_assume_tac o SIMP_RULE bool_ss []) >>
        drule_at (Pat `compile_imm_copy_to_memory _ _ _ _ _ _ _ = _`) allocated_names_imm_copy >>
        asm_simp_tac bool_ss []),
    qexists_tac `\_ _. T` >> conj_tac
    >- (simp_tac bool_ss [] >>
        allocated_names_chain_tac allocated_names_bind_no_result allocated_names_word_loop_tac >>
        FIRST [rpt gen_tac >> disch_then (strip_assume_tac o SIMP_RULE bool_ss []) >>
               drule_at (Pat `emit_void _ _ _ = _`) allocated_names_emit_void >>
               asm_simp_tac bool_ss [EVERY_DEF],
               simp[comp_return_def, ci_mono_refl, added_insts_def]])]) goal;

Theorem allocated_names_ensure_memory[local]:
  allocated_names_action
    (\a. allocated_operand a src /\ (!p. imm = SOME p ==> allocated_operand a p))
    (compile_ensure_in_memory src loc bytes words ctor imm)
    (\op a. allocated_operand a op)
Proof
  Cases_on `loc` >>
  asm_simp_tac (srw_ss()) [compile_ensure_in_memory_def, LET_THM, comp_ignore_bind_def,
    compile_storage_to_memory_def, compile_transient_to_memory_def]
  >- simp[comp_return_def, ci_mono_refl, added_insts_def] >>
  Cases_on `words = 1` >> asm_rewrite_tac[] >>
  allocated_names_chain_tac allocated_names_bind_operand allocated_names_copy_leaf_tac >>
  allocated_names_chain_tac allocated_names_bind_operand allocated_names_copy_leaf_tac >>
  rpt (allocated_names_chain_tac allocated_names_bind_operand NO_TAC) >>
  simp[comp_return_def, ci_mono_refl, added_insts_def]
QED

Theorem allocated_names_unwrap[local]:
  allocated_names_action
    (\a. value_shape_ok (not_fresh_at a) a vv /\
         (!p. ce.ce_imm_alloca = SOME p ==> allocated_operand a p))
    (unwrap_value ce vv) (\op a. allocated_operand a op)
Proof
  Cases_on `vv` >> rewrite_tac[exprLoweringTheory.unwrap_value_def] >>
  simp_tac bool_ss [LET_THM, loweringShapePropsTheory.value_shape_ok_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[plain_operand_def, comp_return_def, ci_mono_refl, added_insts_def] >>
  Cases_on `p.ptr_location` >> Cases_on `is_word_type t` >>
  gvs[plain_operand_def, comp_return_def, ci_mono_refl, added_insts_def] >>
  FIRST [drule_at (Pat `compile_ptr_load _ _ _ _ _ = _`) allocated_names_ptr_load,
         drule_at (Pat `compile_ensure_in_memory _ _ _ _ _ _ _ = _`)
           allocated_names_ensure_memory] >>
  simp[added_insts_def]
QED

Triviality peak_extend_memory_copy_orders_uses:
  allocated_operand a src /\ allocated_operand a byte_count /\
  allocated_operand a scratch /\ allocated_operand a dst /\
  (do peak_extend_stage_copy ce src elem elem byte_count scratch;
      peak_extend_finish_copy ce dst LocMemory elem cap scratch od) a = ((),b) ==>
  !k v. k < LENGTH (added_insts a b) /\
    MEM (Var v) (EL k (added_insts a b)).inst_operands /\
    ~not_fresh_at a v ==>
    ?j. j < k /\ MEM v (EL j (added_insts a b)).inst_outputs
Proof
  simp[peak_extend_stage_copy_def, peak_extend_finish_copy_def,
    compile_copy_memory_dynamic_def, compile_ptr_load_def, compile_ptr_store_def, LET_THM] >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_void_def,
    emit_op_def, emit_def, fresh_var_def, fresh_id_def] >>
  strip_tac >> qpat_x_assum `_ = b` (SUBST1_TAC o SYM) >>
  simp_tac bool_ss [added_insts_def, state_insts_def, all_blocks_def,
    compile_state_accessors, basic_block_accessors, MAP_APPEND, FLAT_APPEND,
    MAP, FLAT, APPEND, APPEND_NIL, GSYM APPEND_ASSOC] >>
  simp[DROP_APPEND2, DROP_LENGTH_APPEND] >> rpt strip_tac >>
  `Var v <> src /\ Var v <> byte_count /\ Var v <> scratch /\ Var v <> dst` by metis_tac[] >>
  rename1 `k < _` >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/
    k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12` by decide_tac >>
  gvs[mk_inst_def] >>
  CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_EXISTS_CONV ALL_CONV)) >> simp[]
QED

Theorem peak_extend_prologue_allocated_names[local]:
  value_shape_ok (not_fresh_at st) st vv /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  unwrap_value ce vv st = (src,raised) /\
  emit_op MLOAD [src] raised = (len,read_len) /\
  emit_op MUL [len; Lit (n2w (type_memory_bytes ce elem))] read_len = (bytes,scaled) /\
  emit_op ADD [Lit 32w; bytes] scaled = (total_op,before_alloc) ==>
  EVERY (shape_inst_names (not_fresh_at before_alloc)) (added_insts st before_alloc) /\
  (!v. total_op = Var v ==> not_fresh_at before_alloc v) /\
  (!v. src = Var v ==> not_fresh_at before_alloc v)
Proof
  strip_tac >>
  `!b. ce.ce_imm_alloca = SOME b ==> allocated_operand st b` by fs[plain_operand_def] >>
  drule_at (Pat `unwrap_value _ _ _ = _`) allocated_names_unwrap >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  drule_at (Pat `emit_op _ _ _ = _`)
    (Q.INST [`opc` |-> `MLOAD`] allocated_names_emit_op) >>
  asm_simp_tac bool_ss [EVERY_DEF, operand_distinct] >> strip_tac >>
  drule_at (Pat `emit_op _ _ _ = _`)
    (Q.INST [`opc` |-> `MUL`] allocated_names_emit_op) >>
  asm_simp_tac bool_ss [EVERY_DEF, operand_distinct] >> strip_tac >>
  drule_at (Pat `emit_op _ _ _ = _`)
    (Q.INST [`opc` |-> `ADD`] allocated_names_emit_op) >>
  asm_simp_tac bool_ss [EVERY_DEF, operand_distinct] >> strip_tac >>
  `ci_mono read_len before_alloc /\
    EVERY (shape_inst_names (not_fresh_at before_alloc)) (added_insts read_len before_alloc)`
    by (irule allocated_names_append >> qexists_tac `scaled` >> asm_rewrite_tac[]) >>
  `ci_mono raised before_alloc /\
    EVERY (shape_inst_names (not_fresh_at before_alloc)) (added_insts raised before_alloc)`
    by (irule allocated_names_append >> qexists_tac `read_len` >> asm_rewrite_tac[]) >>
  metis_tac[allocated_names_append, allocated_operand_mono]
QED

Theorem peak_extend_prologue_names:
  value_shape_ok (not_fresh_at st) st vv /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  unwrap_value ce vv st = (src,raised) /\
  emit_op MLOAD [src] raised = (len,read_len) /\
  emit_op MUL [len; Lit (n2w (type_memory_bytes ce elem))] read_len = (bytes,scaled) /\
  emit_op ADD [Lit 32w; bytes] scaled = (total_op,before_alloc) ==>
  EVERY (shape_inst_names (not_fresh_at before_alloc)) (added_insts st before_alloc) /\
  (!v. total_op = Var v ==> not_fresh_at before_alloc v)
Proof
  metis_tac[peak_extend_prologue_allocated_names]
QED

Theorem peak_split_unique_opcode:
  FILTER (\i. i.inst_opcode = opc) (prefix ++ i::tail) = [i] /\
  i.inst_opcode = opc ==>
  SPLITP (\i. i.inst_opcode = opc) (prefix ++ i::tail) = (prefix,i::tail)
Proof
  simp[FILTER_APPEND_DISTRIB] >> strip_tac >>
  `FILTER (\i. i.inst_opcode = opc) prefix = []` by
    (Cases_on `FILTER (\i. i.inst_opcode = opc) prefix` >> fs[]) >>
  `EVERY (\i. i.inst_opcode <> opc) prefix` by fs[FILTER_EQ_NIL, EVERY_MEM] >>
  `~EXISTS (\i. i.inst_opcode = opc) prefix` by fs[EVERY_MEM, EXISTS_MEM] >>
  asm_simp_tac (srw_ss()) [rich_listTheory.SPLITP_APPEND, SPLITP]
QED

Theorem peak_extend_closed_slices:
  compile_state_ok st /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  unwrap_value ce vv st = (src,sa) /\
  stage_extend_source ce src sty elem sa = (scratch,sf) /\
  value_shape_ok (not_fresh_at st) st vv /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) ==>
  ?before_alloc after_alloc before_restore bytes_op len payload read_len scaled.
    emit_op MLOAD [src] sa = (len,read_len) /\
    emit_op MUL [len;Lit (n2w (type_memory_bytes ce elem))] read_len = (payload,scaled) /\
    emit_op ADD [Lit 32w;payload] scaled = (bytes_op,before_alloc) /\
    compile_alloc_dynamic bytes_op before_alloc = (scratch,after_alloc) /\
    (sty = elem ==> compile_copy_memory_dynamic scratch src bytes_op after_alloc = ((),sf)) /\
    peak_copy_step st before_alloc /\ peak_copy_step after_alloc sf /\
    peak_copy_step sf before_restore /\
    emit_void SETFMP [scratch] before_restore = ((),st') /\
    (!v. MEM (Var v) [src;bytes_op;scratch] ==> not_fresh_at after_alloc v) /\
    added_insts st st' = added_insts st before_alloc ++
      [mk_inst before_alloc.cs_next_id DALLOCA [bytes_op]
        [STRING #"%" (toString before_alloc.cs_next_var)]] ++
      added_insts after_alloc before_restore ++
      [mk_inst before_restore.cs_next_id SETFMP [scratch] []]
Proof
  strip_tac >> drule_all_then strip_assume_tac peak_extend_run_boundaries_with_var_bounds >>
  rename1 `compile_alloc_dynamic bytes_op before_alloc = (root_op,after_alloc)` >>
  qpat_x_assum `unwrap_value ce vv st = (_,raised)` mp_tac >>
  asm_rewrite_tac[pairTheory.PAIR_EQ] >>
  disch_then (map_every (SUBST_ALL_TAC o SYM) o CONJUNCTS) >>
  `root_op = scratch /\ peak_extend_stage_copy ce src sty elem bytes_op root_op after_alloc = ((),sf)` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`stage_extend_source ce src sty elem sa = _`,`compile_alloc_dynamic bytes_op before_alloc = _`,
        `emit_op ADD [Lit 32w;_] _ = (bytes_op,before_alloc)`,
        `emit_op MUL _ _ = (_,scaled)`,`emit_op MLOAD _ _ = (_,read_len)`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[stage_extend_source_def,peak_extend_stage_copy_def,peak_extend_stage_body_def,
       LET_THM,comp_bind_assoc,comp_ignore_bind_def] >>
     simp[comp_bind_def,comp_return_def, pairTheory.pair_case_thm] >>
     rpt strip_tac >> pairarg_tac >> gvs[oneTheory.one]) >>
  `compile_state_ok before_alloc` by fs[peak_copy_step_def,peak_emit_step_def] >>
  drule_all_then strip_assume_tac peak_alloc_append >>
  `compile_state_ok after_alloc` by fs[peak_emit_step_def] >>
  `peak_copy_step after_alloc sf` by
    metis_tac[peak_copy_action_result,peak_extend_stage_copy_action] >>
  `peak_copy_step sf before_restore` by
    (qpat_assum `peak_extend_stage_copy _ _ _ _ _ _ after_alloc = _` (fn th =>
       qpat_assum `comp_ignore_bind _ _ after_alloc = _`
         (assume_tac o SIMP_RULE bool_ss [comp_ignore_bind_def,comp_bind_def,pairTheory.UNCURRY,pairTheory.SND,LET_THM,th])) >>
     `compile_state_ok sf` by fs[peak_copy_step_def,peak_emit_step_def] >>
     metis_tac[peak_copy_action_result,peak_extend_finish_copy_action]) >>
  qpat_x_assum `root_op = scratch` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `root_op = Var _` SUBST_ALL_TAC >>
  rename1 `emit_op MLOAD [src] sa = (len,read_len)` >>
  rename1 `emit_op MUL _ read_len = (payload,scaled)` >>
  qexistsl_tac [`before_alloc`,`after_alloc`,`before_restore`,`bytes_op`,`len`,`payload`,`read_len`,`scaled`] >>
  asm_rewrite_tac[] >> conj_tac >- (strip_tac >> fs[peak_extend_stage_copy_def]) >>
  drule_all_then strip_assume_tac peak_extend_prologue_allocated_names >>
  RULE_ASSUM_TAC BETA_RULE >>
  simp[MEM,not_fresh_at_def] >> rpt strip_tac >>
  gvs[not_fresh_at_def,ASCIInumbersTheory.toString_inj] >> decide_tac
QED

Theorem peak_extend_window_names_with_use_order:
  compile_state_ok st /\
  value_shape_ok (not_fresh_at st) st vv /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  added_insts st st' = prefix ++ alloc::(inside ++ restore::suffix) /\
  alloc.inst_opcode = DALLOCA /\ restore.inst_opcode = SETFMP ==>
  ?before_alloc after_alloc before_restore.
    prefix = added_insts st before_alloc /\
    inside = added_insts after_alloc before_restore /\ suffix = [] /\
    peak_copy_step after_alloc before_restore /\
    st.cs_next_var <= before_alloc.cs_next_var /\
    (!i v. MEM i inside /\ MEM v i.inst_outputs ==>
      ~not_fresh_at before_alloc v /\ not_fresh_at st' v) /\
    alloc.inst_outputs = [STRING #"%" (toString before_alloc.cs_next_var)] /\
    EVERY (shape_inst_names (not_fresh_at before_alloc)) prefix /\
    (!v. MEM (Var v) alloc.inst_operands ==> not_fresh_at before_alloc v) /\
    (loc = LocMemory /\ sty = elem /\ plain_operand (not_fresh_at st) st dst ==>
     !k v. k < LENGTH inside /\ MEM (Var v) (EL k inside).inst_operands /\
       ~not_fresh_at after_alloc v ==> ?j. j < k /\ MEM v (EL j inside).inst_outputs)
Proof
  strip_tac >> drule_all peak_extend_run_boundaries_with_var_bounds >> strip_tac >>
  rename1 `emit_op ADD [Lit 32w; _] _ = (total_op,before_alloc)` >>
  drule_all peak_extend_prologue_allocated_names >> strip_tac >>
  qabbrev_tac `opener = mk_inst before_alloc.cs_next_id DALLOCA [total_op]
    [STRING #"%" (toString before_alloc.cs_next_var)]` >>
  qabbrev_tac `closer = mk_inst before_restore.cs_next_id SETFMP
    [Var (STRING #"%" (toString before_alloc.cs_next_var))] []` >>
  `opener.inst_opcode = DALLOCA /\ closer.inst_opcode = SETFMP` by
    simp[Abbr `opener`, Abbr `closer`, mk_inst_def] >>
  `!i. MEM i (added_insts st before_alloc ++ added_insts after_alloc before_restore) ==>
       i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP` by
    (fs[peak_copy_step_def, EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  `!opc. (opc = DALLOCA \/ opc = SETFMP) ==>
    FILTER (\i. i.inst_opcode = opc) (added_insts st before_alloc) = [] /\
    FILTER (\i. i.inst_opcode = opc) (added_insts after_alloc before_restore) = []` by
     (fs[FILTER_EQ_NIL, EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  `FILTER (\i. i.inst_opcode = DALLOCA) (added_insts st st') = [opener] /\
    FILTER (\i. i.inst_opcode = SETFMP) (added_insts st st') = [closer]` by
     (RULE_ASSUM_TAC (REWRITE_RULE [GSYM APPEND_ASSOC]) >>
      qpat_x_assum `added_insts st st' = added_insts st before_alloc ++ _` SUBST1_TAC >>
      asm_simp_tac (srw_ss()) [FILTER_APPEND_DISTRIB]) >>
  `MEM alloc (added_insts st st') /\ MEM restore (added_insts st st')` by
    (qpat_x_assum `added_insts st st' = prefix ++ _` SUBST1_TAC >> simp[MEM_APPEND]) >>
  `MEM alloc (FILTER (\i. i.inst_opcode = DALLOCA) (added_insts st st')) /\
    MEM restore (FILTER (\i. i.inst_opcode = SETFMP) (added_insts st st'))`
    by asm_simp_tac (srw_ss()) [MEM_FILTER] >>
  `alloc = opener /\ restore = closer` by
    (qpat_x_assum `MEM alloc (FILTER _ _)` mp_tac >>
     qpat_x_assum `MEM restore (FILTER _ _)` mp_tac >> asm_rewrite_tac[MEM] >> strip_tac >> asm_rewrite_tac[]) >>
  `SPLITP (\i. i.inst_opcode = DALLOCA) (added_insts st st') =
    (prefix,alloc::(inside ++ restore::suffix))` by
     (qpat_assum `added_insts st st' = prefix ++ _` SUBST1_TAC >>
      irule peak_split_unique_opcode >>
      qpat_assum `added_insts st st' = prefix ++ _` (once_rewrite_tac o single o GSYM) >>
      asm_rewrite_tac[]) >>
  `SPLITP (\i. i.inst_opcode = DALLOCA) (added_insts st st') =
    (added_insts st before_alloc,opener::(added_insts after_alloc before_restore ++ [closer]))` by
     (RULE_ASSUM_TAC (REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
      qpat_assum `added_insts st st' = added_insts st before_alloc ++ _` SUBST1_TAC >>
      irule peak_split_unique_opcode >>
      qpat_assum `added_insts st st' = added_insts st before_alloc ++ _`
        (once_rewrite_tac o single o GSYM) >> asm_rewrite_tac[]) >>
  `prefix = added_insts st before_alloc /\
    inside ++ closer::suffix = added_insts after_alloc before_restore ++ [closer]`
    by metis_tac[pairTheory.PAIR_EQ, CONS_11] >>
  `FILTER (\i. i.inst_opcode = SETFMP) (inside ++ closer::suffix) = [closer]` by
    (qpat_assum `inside ++ closer::suffix = _` SUBST1_TAC >>
     asm_simp_tac (srw_ss()) [FILTER_APPEND_DISTRIB]) >>
  `SPLITP (\i. i.inst_opcode = SETFMP) (inside ++ closer::suffix) = (inside,closer::suffix)`
    by (irule peak_split_unique_opcode >> asm_rewrite_tac[]) >>
  `SPLITP (\i. i.inst_opcode = SETFMP) (inside ++ closer::suffix) =
    (added_insts after_alloc before_restore,[closer])` by
     (qpat_assum `inside ++ closer::suffix = _` SUBST1_TAC >>
      irule (SIMP_RULE bool_ss [APPEND]
        (Q.INST [`opc` |-> `SETFMP`, `tail` |-> `[]`] peak_split_unique_opcode)) >>
      asm_simp_tac (srw_ss()) [FILTER_APPEND_DISTRIB]) >>
  `!i v. MEM i (added_insts after_alloc before_restore) /\ MEM v i.inst_outputs ==>
      ~not_fresh_at before_alloc v /\ not_fresh_at st' v` by
    (rpt gen_tac >> strip_tac >>
     drule_all_then strip_assume_tac (Q.INST [`st` |-> `after_alloc`,
       `st'` |-> `before_restore`] peak_copy_output_interval) >>
     conj_tac
     >- (strip_tac >>
         `before_alloc.cs_next_var <= after_alloc.cs_next_var` by decide_tac >>
         metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]) >>
     irule loweringShapeDefsTheory.not_fresh_at_mono >>
     qexists_tac `before_restore` >> simp[]) >>
  qexistsl_tac [`before_alloc`,`after_alloc`,`before_restore`] >>
  gvs[Abbr `opener`, mk_inst_def] >> conj_tac
  >- first_assum ACCEPT_TAC >>
  strip_tac >> gvs[] >>
  `compile_state_ok before_alloc` by fs[peak_copy_step_def, peak_emit_step_def] >>
  drule_all_then strip_assume_tac peak_alloc_append >>
  `st.cs_next_var <= after_alloc.cs_next_var` by decide_tac >>
  `allocated_operand after_alloc dst` by
    (fs[plain_operand_def] >> rpt strip_tac >>
     irule loweringShapeDefsTheory.not_fresh_at_mono >> qexists_tac `st` >> simp[]) >>
  `before_alloc.cs_next_var <= after_alloc.cs_next_var` by decide_tac >>
  `allocated_operand after_alloc src /\ allocated_operand after_alloc total_op` by
    (rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
     qexists_tac `before_alloc` >> simp[]) >>
  `allocated_operand after_alloc (Var (STRING #"%"
       (toString before_alloc.cs_next_var)))` by
    (rw[not_fresh_at_def] >> simp[ASCIInumbersTheory.toString_inj] >> decide_tac) >>
  qpat_x_assum `scratch = _` SUBST_ALL_TAC >>
  rpt gen_tac >> strip_tac >>
  irule (Q.INST [`ce` |-> `ce`, `src` |-> `src`, `dst` |-> `dst`,
                 `elem` |-> `elem`, `cap` |-> `cap`, `byte_count` |-> `total_op`,
                 `scratch` |-> `Var (STRING #"%" (toString before_alloc.cs_next_var))`]
    peak_extend_memory_copy_orders_uses) >>
  asm_rewrite_tac[] >>
  qexistsl_tac [`before_alloc`, `cap`, `ce`, `dst`, `elem`, `src`, `total_op`] >>
  asm_rewrite_tac[]
QED

Theorem peak_extend_window_bounds_with_use_order:
  compile_state_ok st /\
  value_shape_ok (not_fresh_at st) st vv /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  added_insts st st' = prefix ++ alloc::(inside ++ restore::suffix) /\
  alloc.inst_opcode = DALLOCA /\ restore.inst_opcode = SETFMP ==>
  ?before_alloc after_alloc before_restore.
    prefix = added_insts st before_alloc /\
    inside = added_insts after_alloc before_restore /\ suffix = [] /\
    peak_copy_step after_alloc before_restore /\
    alloc.inst_outputs = [STRING #"%" (toString before_alloc.cs_next_var)] /\
    EVERY (shape_inst_names (not_fresh_at before_alloc)) prefix /\
    (!v. MEM (Var v) alloc.inst_operands ==> not_fresh_at before_alloc v) /\
    (loc = LocMemory /\ sty = elem /\ plain_operand (not_fresh_at st) st dst ==>
     !k v. k < LENGTH inside /\ MEM (Var v) (EL k inside).inst_operands /\
       ~not_fresh_at after_alloc v ==> ?j. j < k /\ MEM v (EL j inside).inst_outputs)
Proof
  strip_tac >> drule_all_then strip_assume_tac peak_extend_window_names_with_use_order >>
  qexistsl_tac [`before_alloc`, `after_alloc`, `before_restore`] >> simp[]
QED

Theorem peak_extend_window_bounds:
  compile_state_ok st /\
  value_shape_ok (not_fresh_at st) st vv /\
  (!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  added_insts st st' = prefix ++ alloc::(inside ++ restore::suffix) /\
  alloc.inst_opcode = DALLOCA /\ restore.inst_opcode = SETFMP ==>
  ?before_alloc after_alloc before_restore.
    prefix = added_insts st before_alloc /\
    inside = added_insts after_alloc before_restore /\ suffix = [] /\
    peak_copy_step after_alloc before_restore /\
    alloc.inst_outputs = [STRING #"%" (toString before_alloc.cs_next_var)] /\
    EVERY (shape_inst_names (not_fresh_at before_alloc)) prefix /\
    (!v. MEM (Var v) alloc.inst_operands ==> not_fresh_at before_alloc v)
Proof
  metis_tac[peak_extend_window_bounds_with_use_order]
QED

Theorem peak_extend_root_interval:
  compile_state_ok st /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  MEM alloc (added_insts st st') /\ alloc.inst_opcode = DALLOCA /\
  alloc.inst_outputs = [root] ==>
  ~not_fresh_at st root /\ not_fresh_at st' root
Proof
  strip_tac >> drule_all peak_extend_run_boundaries_with_var_bounds >> strip_tac >>
  `!i. MEM i (added_insts st before_alloc ++ added_insts after_alloc before_restore) ==>
       i.inst_opcode <> DALLOCA` by
    (fs[peak_copy_step_def, EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  qpat_assum `added_insts st st' = _` (fn eq =>
    qpat_x_assum `MEM alloc (added_insts st st')`
      (mp_tac o REWRITE_RULE [eq, MEM_APPEND, MEM])) >>
  qpat_x_assum `!i. MEM i _ ==> i.inst_opcode <> DALLOCA`
    (mp_tac o Q.SPEC `alloc`) >>
  rw[MEM_APPEND, mk_inst_def] >>
  gvs[mk_inst_def, not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
  decide_tac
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

Theorem dalloca_windows_all_accepted:
  (!chunk k. window chunk k) ==> preserves_dalloca_windows window m
Proof
  strip_tac >>
  `!insts. dalloca_windows window insts` by
    (rw[dalloca_windows_def] >> qexistsl_tac [`[]`, `insts`, `[]`, `j`] >> simp[]) >>
  simp[preserves_dalloca_windows_def, compiler_dalloca_windows_def, EVERY_MEM]
QED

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
  strip_tac >> fs[create_blueprint_dalloca_chunk_def] >>
  simp[create_blueprint_dalloca_window_def] >>
  qexistsl_tac [`prefix`, `chunk`,
      `suffix`, `target`,
      `value`, `salt`,
      `offset`, `code`,
      `args_ptr`, `args_len`,
      `STRING #"%" (toString sa.cs_next_var)`, `STRING #"%" (toString (sa.cs_next_var + 1))`,
      `STRING #"%" (toString (sa.cs_next_var + 2))`, `if args_len = Lit 0w then STRING #"%" (toString (sa.cs_next_var + 2)) else STRING #"%" (toString (sa.cs_next_var + 3))`] >>
  Cases_on `salt` >> Cases_on `args_len = Lit 0w` >>
  gvs[compile_alloc_dynamic_def, compile_copy_memory_dynamic_def, emit_op_def, emit_void_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def] >>
  PURE_REWRITE_TAC [emitted_insts_def, GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
  simp[mk_inst_def, EL_APPEND_EQN, fresh_var_distinct, DROP_LENGTH_APPEND]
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
    ?bb prefix chunk suffix target value salt
       code shifted preamble size alloc_ptr code_dst buf len result.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      bb.bb_instructions = prefix ++ chunk ++ suffix /\
      s.vs_inst_idx = LENGTH prefix + 5 /\
      i = EL 5 chunk /\
      ALL_DISTINCT [code; shifted; preamble; size; alloc_ptr;
                    code_dst; buf; len; result] /\
      MAP (\j. (j.inst_opcode,j.inst_operands,j.inst_outputs)) chunk =
        [(EXTCODESIZE,[target],[code]);
         (ASSERT,[Var code],[]);
         (SHL,[Lit 56w;Var code],[shifted]);
         (OR,[Lit 0x620000003d81600b3d39f3w;Var shifted],[preamble]);
         (ADD,[Var code;Lit 32w],[size]);
         (DALLOCA,[Var size],[alloc_ptr]);
         (MSTORE,[Var alloc_ptr;Var preamble],[]);
         (ADD,[Var alloc_ptr;Lit 32w],[code_dst]);
         (EXTCODECOPY,[target;Var code_dst;Lit 0w;Var code],[]);
         (ADD,[Var alloc_ptr;Lit 21w],[buf]);
         (ADD,[Var code;Lit 11w],[len]);
         case salt of
           NONE => (CREATE,[value;Var buf;Var len],[result])
         | SOME salt_op => (CREATE2,[value;Var buf;Var len;salt_op],[result])]
End

Theorem create_copy_dalloca_chunk_to_window:
  create_copy_dalloca_chunk chunk k /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = prefix ++ chunk ++ suffix /\
  s.vs_inst_idx = LENGTH prefix + k /\
  i = EL s.vs_inst_idx bb.bb_instructions ==>
  create_copy_dalloca_window fn i s
Proof
  strip_tac >> fs[create_copy_dalloca_chunk_def] >>
  simp[create_copy_dalloca_window_def] >>
  qexistsl_tac [`prefix`, `chunk`,
      `suffix`, `target`,
      `value`, `salt`,
      `STRING #"%" (toString sa.cs_next_var)`, `STRING #"%" (toString (sa.cs_next_var + 1))`,
      `STRING #"%" (toString (sa.cs_next_var + 2))`, `STRING #"%" (toString (sa.cs_next_var + 3))`,
      `STRING #"%" (toString (sa.cs_next_var + 4))`, `STRING #"%" (toString (sa.cs_next_var + 5))`,
      `STRING #"%" (toString (sa.cs_next_var + 6))`, `STRING #"%" (toString (sa.cs_next_var + 7))`,
      `STRING #"%" (toString (sa.cs_next_var + 8))`] >>
  Cases_on `salt` >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss())
    [compile_alloc_dynamic_def, emit_op_def, emit_void_def,
     comp_bind_def, comp_ignore_bind_def, comp_return_def,
     fresh_id_def, fresh_var_def, emit_def]) >>
  gvs[] >>
  PURE_REWRITE_TAC [emitted_insts_def, GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
  simp[mk_inst_def, EL_APPEND_EQN, fresh_var_distinct, DROP_LENGTH_APPEND]
QED

Theorem create_copy_dalloca_window_parts:
  create_copy_dalloca_window fn i s ==>
  ?bb prefix prologue middle effect suffix chunk.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    bb.bb_instructions = prefix ++ chunk ++ suffix /\
    chunk = prologue ++ i :: middle ++ [effect] /\
    s.vs_inst_idx = LENGTH prefix + 5 /\
    LENGTH prologue = 5 /\ LENGTH middle = 5 /\
    EVERY (\j. ~is_terminator j.inst_opcode /\ j.inst_opcode <> PHI /\
               j.inst_opcode <> INVOKE) prologue /\
    i.inst_opcode = DALLOCA /\
    MEM effect.inst_opcode [CREATE; CREATE2] /\
    DROP s.vs_inst_idx bb.bb_instructions = i :: middle ++ effect :: suffix /\
    EL (LENGTH prefix + 4) bb.bb_instructions = EL 4 chunk /\
    (EL 4 chunk).inst_opcode <> PHI /\ (EL 4 chunk).inst_opcode <> INVOKE /\
    ~is_terminator (EL 4 chunk).inst_opcode /\
    EVERY (\j. ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
               j.inst_opcode <> ASSERT /\
               ~MEM j.inst_opcode [DALLOCA;CALL;STATICCALL;DELEGATECALL;
                                   CREATE;CREATE2]) middle
Proof
  disch_then (strip_assume_tac o PURE_REWRITE_RULE [create_copy_dalloca_window_def]) >>
  qexistsl_tac [`bb`, `prefix`, `TAKE 5 chunk`, `TAKE 5 (DROP 6 chunk)`,
               `EL 11 chunk`, `suffix`, `chunk`] >>
  Cases_on `salt` >> fs[MAP_EQ_CONS, MAP_EQ_NIL] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  simp[EL_APPEND_EQN, is_terminator_def] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
  PURE_ONCE_REWRITE_TAC [DROP_APPEND] >>
  simp[DROP_LENGTH_TOO_LONG]
QED

Theorem create_copy_dalloca_window_size:
  create_copy_dalloca_window fn i point /\
  lookup_block point.vs_current_bb fn.fn_blocks = SOME bb /\
  account_code_lengths_ok s.vs_accounts /\
  run_inst_seq (TAKE 5 (DROP (point.vs_inst_idx - 5) bb.bb_instructions)) s = OK t ==>
  ?op sz. i.inst_operands = [op] /\ eval_operand op t = SOME sz /\ w2n sz < 2 ** 64
Proof
  strip_tac >> fs[create_copy_dalloca_window_def] >>
  Cases_on `salt` >> fs[MAP_EQ_CONS, MAP_EQ_NIL] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  rpt (qpat_x_assum `_ = (j:instruction).inst_operands` (assume_tac o SYM)) >>
  rpt (qpat_x_assum `_ = (j:instruction).inst_outputs` (assume_tac o SYM)) >>
  qpat_x_assum `run_inst_seq _ _ = _` mp_tac >>
  PURE_ASM_REWRITE_TAC [ADD_SUB] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
  PURE_ONCE_REWRITE_TAC [DROP_APPEND] >>
  simp[DROP_LENGTH_TOO_LONG] >>
  simp[run_inst_seq_def, step_inst_base_opcode_eqs, exec_read1_def,
       exec_pure2_def, bind_outputs_def, lookup_var_update_var] >>
  simp[AllCaseEqs()] >> strip_tac >>
  gvs[eval_operand_def, lookup_var_update_var] >>
  fs[account_code_lengths_ok_def] >>
  rename1 `eval_operand _ s = SOME addr` >>
  qpat_assum `!a. LENGTH (lookup_account a s.vs_accounts).code <= _`
    (qspec_then `w2w addr` assume_tac) >>
  `LENGTH (lookup_account (w2w addr) s.vs_accounts).code + 32 < dimword (:256)` by
    (simp[dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >> decide_tac) >>
  rename1 `[Var alloc_size] = (alloc:instruction).inst_operands` >>
  qexistsl_tac [`Var alloc_size`,
    `n2w (LENGTH (lookup_account (w2w addr) s.vs_accounts).code + 32)`] >>
  drule create_copy_prefix_size_bound >>
  simp[eval_operand_def, lookup_var_update_var, word_add_n2w, w2n_n2w,
       arithmeticTheory.LESS_MOD] >>
  decide_tac
QED

Theorem create_copy_dalloca_window_geometry:
  create_copy_dalloca_window fn i pre /\
  lookup_block pre.vs_current_bb fn.fn_blocks = SOME bb /\
  run_inst_seq [EL (pre.vs_inst_idx - 1) bb.bb_instructions] seed = OK pre /\
  run_inst_seq (TAKE 6 (DROP pre.vs_inst_idx bb.bb_instructions)) pre = OK ready /\
  effect = EL (pre.vs_inst_idx + 6) bb.bb_instructions /\
  eval_operands effect.inst_operands ready = SOME ws /\
  i.inst_operands = [op] /\ eval_operand op pre = SOME sz ==>
  ?value len salt.
    ((effect.inst_opcode = CREATE /\ ws = [value; pre.vs_fmp + 21w; len]) \/
      (effect.inst_opcode = CREATE2 /\ ws = [value; pre.vs_fmp + 21w; len; salt])) /\
    sz = len + 21w
Proof
  strip_tac >> fs[create_copy_dalloca_window_def] >>
  Cases_on `salt` >> fs[MAP_EQ_CONS, MAP_EQ_NIL] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  rpt (qpat_x_assum `_ = (j:instruction).inst_operands` (assume_tac o SYM)) >>
  rpt (qpat_x_assum `_ = (j:instruction).inst_outputs` (assume_tac o SYM)) >>
  qpat_x_assum `run_inst_seq [_] seed = OK pre` mp_tac >>
  simp[EL_APPEND_EQN, run_inst_seq_def, step_inst_base_opcode_eqs,
       exec_pure2_def, bind_outputs_def, eval_operand_def, lookup_var_update_var] >>
  simp[AllCaseEqs()] >> strip_tac >>
  qpat_x_assum `run_inst_seq _ pre = OK ready` mp_tac >>
  simp[] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
  PURE_ONCE_REWRITE_TAC [DROP_APPEND] >> simp[DROP_LENGTH_TOO_LONG] >>
  simp[run_inst_seq_def, step_inst_base_opcode_eqs, exec_pure2_def,
       exec_write2_def, bind_outputs_def, eval_operand_def, lookup_var_update_var] >>
  simp[AllCaseEqs()] >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >>
  rpt (qpat_x_assum `_ = (_:instruction).inst_operands` (assume_tac o SYM)) >>
  let
    val memory_fields = map
      (SIMP_CONV (srw_ss()) [mstore_def, write_memory_with_expansion_def])
      [``(mstore off value st).vs_vars``,
       ``(write_memory_with_expansion off data st).vs_vars``]
  in
    gvs (memory_fields @ [EL_APPEND_EQN, eval_operands_def, eval_operand_def,
      update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE,
      AllCaseEqs()])
  end >>
  simp[GSYM WORD_ADD_ASSOC, word_add_n2w]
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

Definition inf_return_dalloca_chunk_def:
  inf_return_dalloca_chunk chunk k <=>
    ?val_op bt n ce sa sr x.
      (bt = BaseT (BytesT (Dynamic n)) \/ bt = BaseT (StringT n)) /\
      compile_external_inf_return val_op
        (type_to_abi_enc_info ce.ce_struct_fields ce (TupleT [bt])) sa = (x,sr) /\
      sr.cs_current_bb = sa.cs_current_bb /\
      chunk = DROP (LENGTH sa.cs_current_insts) sr.cs_current_insts /\
      k < LENGTH chunk /\ (EL k chunk).inst_opcode = DALLOCA /\
      (!j. j < LENGTH chunk /\ j <> k ==> (EL j chunk).inst_opcode <> DALLOCA)
End

Definition inf_return_dalloca_window_def:
  inf_return_dalloca_window fn i s <=>
    ?bb prefix chunk suffix k.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      bb.bb_instructions = prefix ++ chunk ++ suffix /\
      s.vs_inst_idx = LENGTH prefix + k /\
      i = EL k chunk /\
      inf_return_dalloca_chunk chunk k
End

Theorem active_inst_dalloca_regions:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\ i.inst_opcode = DALLOCA /\
  function_dalloca_windows (\chunk k. raw_call_dalloca_chunk chunk k \/
    create_copy_dalloca_chunk chunk k \/ create_blueprint_dalloca_chunk chunk k \/ inf_return_dalloca_chunk chunk k) fn ==>
  raw_call_dalloca_window fn i s \/ create_copy_dalloca_window fn i s \/
  create_blueprint_dalloca_window fn i s \/ inf_return_dalloca_window fn i s \/ extend_dalloca_window fn i s
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   i = EL s.vs_inst_idx bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  qpat_x_assum `function_dalloca_windows _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [function_dalloca_windows_def]) >>
  first_x_assum (qspecl_then [`bb`, `s.vs_inst_idx`] mp_tac) >>
  (impl_tac >- fs[]) >>
  simp[dalloca_region_at_def] >> strip_tac
  >- metis_tac[raw_call_dalloca_chunk_to_window, ADD_COMM]
  >- metis_tac[create_copy_dalloca_chunk_to_window, ADD_COMM]
  >- metis_tac[create_blueprint_dalloca_chunk_to_window, ADD_COMM]
  >- (DISJ2_TAC >> DISJ2_TAC >> DISJ2_TAC >> DISJ1_TAC >>
      simp[inf_return_dalloca_window_def] >>
      qexistsl_tac [`prefix`,`chunk`,`suffix`,`k`] >>
      simp[EL_APPEND_EQN, ADD_COMM] >> decide_tac) >>
  metis_tac[loweringCallBudgetHistoryTheory.extend_dalloca_window_def]
QED

(* Evaluate one primitive before substituting its state into the continuation. *)
val inf_return_emit_conv = SIMP_CONV (srw_ss())
  [emit_op_def, emit_void_def, emit_inst_def, comp_bind_def, comp_ignore_bind_def,
   comp_return_def, fresh_id_def, fresh_var_def, emit_def, LET_THM];

val inf_return_advance = CONV_TAC (LAND_CONV (LAND_CONV
  (REWR_CONV comp_bind_def THENC TRY_CONV (REWR_CONV LET_THM) THENC
   RAND_CONV inf_return_emit_conv THENC pairLib.PAIRED_BETA_CONV THENC
   TRY_CONV (RATOR_CONV BETA_CONV))));

Theorem compile_external_inf_return_chunk[local]:
  (?n. bt = BaseT (BytesT (Dynamic n)) \/ bt = BaseT (StringT n)) /\
  compile_external_inf_return val_op
    (type_to_abi_enc_info ce.ce_struct_fields ce (TupleT [bt])) sa = (x,sr) ==>
  sr.cs_blocks = sa.cs_blocks /\ sr.cs_current_bb = sa.cs_current_bb /\
  sr.cs_next_label = sa.cs_next_label /\
  ?chunk. sr.cs_current_insts = sa.cs_current_insts ++ chunk /\
    MAP (\i. i.inst_opcode) chunk =
      [MLOAD; NOT; ADD; AND; LT; ISZERO; ASSERT;
       ADD; LT; ISZERO; ASSERT; ADD; LT; ISZERO; ASSERT; DALLOCA;
       ALLOCA; MSTORE; ADD; ADD; MLOAD; ADD; MLOAD; ADD; AND; ADD;
       MSTORE; ADD; MCOPY; NOT; ADD; AND; ADD; MSTORE; ADD; MSTORE; MLOAD; RETURN]
Proof
  strip_tac >>
  qpat_x_assum `compile_external_inf_return _ _ _ = _` mp_tac >>
  gvs[] >>
  simp[compile_external_inf_return_def, compile_bytestring_rounded_len_def,
       exprLoweringTheory.compile_safe_add_def, compile_alloc_dynamic_def,
       exprLoweringTheory.type_to_abi_enc_info_def, is_abi_dynamic_def,
       abi_embedded_static_size_def, compile_abi_encode_child_def, compile_alloc_buffer_def,
       type_bits_def, is_signed_type_def, LET_THM,
       comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  ntac 6 inf_return_advance >>
  ntac 6 inf_return_advance >>
  ntac 6 inf_return_advance >>
  ntac 6 inf_return_advance >>
  ntac 6 inf_return_advance >>
  rpt (CHANGED_TAC inf_return_advance) >>
  CONV_TAC (LAND_CONV (LAND_CONV inf_return_emit_conv)) >>
  REWRITE_TAC [pairTheory.PAIR_EQ] >> strip_tac >>
  qpat_x_assum `_ = sr` (SUBST1_TAC o SYM) >>
  simp[] >> PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
  simp[mk_inst_def]
QED

Theorem inf_return_chunk_tail:
  inf_return_dalloca_chunk chunk k ==>
  ?steps ret. DROP k chunk = steps ++ [ret] /\ ret.inst_opcode = RETURN /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE) steps /\
    (!j. 0 < j /\ j < LENGTH steps ==> (EL j steps).inst_opcode <> DALLOCA)
Proof
  strip_tac >> fs[inf_return_dalloca_chunk_def] >>
  drule_at (Pat `compile_external_inf_return _ _ _ = _`)
    compile_external_inf_return_chunk >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  gvs[DROP_LENGTH_APPEND] >>
  rename1 `MAP (\i. i.inst_opcode) suffix = _` >>
  `LENGTH suffix = 38` by
    (qpat_assum `MAP _ suffix = _` (mp_tac o AP_TERM ``LENGTH:opcode list -> num``) >> simp[]) >>
  `suffix <> []` by (CCONTR_TAC >> fs[]) >>
  `(EL 15 suffix).inst_opcode = DALLOCA` by
    (qpat_assum `MAP _ suffix = _` (mp_tac o AP_TERM ``EL 15:opcode list -> opcode``) >>
     simp[EL_MAP]) >>
  `k = 15` by (qpat_x_assum `!j. _ ==> _` (qspec_then `15` mp_tac) >> simp[]) >> gvs[] >>
  (qexistsl_tac [`TAKE 22 (DROP 15 suffix)`, `EL 37 suffix`] >>
   conj_tac
   >- (`DROP 37 suffix = [EL 37 suffix]` by
         (mp_tac (Q.ISPECL [`suffix:instruction list`, `38`] DROP_PREn_LAST_CONS) >>
          simp[LAST_EL, TAKE_LENGTH_ID_rwt, DROP_LENGTH_TOO_LONG]) >>
       mp_tac (Q.ISPECL [`22`, `DROP 15 (suffix:instruction list)`] TAKE_DROP) >>
       PURE_REWRITE_TAC [DROP_DROP_T] >> simp[]) >>
   conj_tac
   >- (qpat_assum `MAP _ suffix = _` (mp_tac o AP_TERM ``EL 37:opcode list -> opcode``) >>
       simp[EL_MAP]) >>
   conj_tac
   >- (mp_tac (Q.ISPECL [`\op. ~is_terminator op /\ op <> INVOKE`,
          `\i:instruction. i.inst_opcode`, `TAKE 22 (DROP 15 (suffix:instruction list))`] EVERY_MAP) >>
       simp[MAP_DROP, MAP_TAKE, is_terminator_def, TAKE_def, DROP_def]) >>
   simp[LENGTH_TAKE, LENGTH_DROP, EL_TAKE, EL_DROP] >>
   rpt strip_tac >> first_x_assum irule >> decide_tac)
QED

Theorem inf_return_chunk_index[local]:
  MAP (\i. i.inst_opcode) chunk =
      [MLOAD; NOT; ADD; AND; LT; ISZERO; ASSERT;
       ADD; LT; ISZERO; ASSERT; ADD; LT; ISZERO; ASSERT; DALLOCA;
       ALLOCA; MSTORE; ADD; ADD; MLOAD; ADD; MLOAD; ADD; AND; ADD;
       MSTORE; ADD; MCOPY; NOT; ADD; AND; ADD; MSTORE; ADD; MSTORE; MLOAD; RETURN] /\
  j < LENGTH chunk ==>
  ((EL j chunk).inst_opcode = DALLOCA <=> j = 15)
Proof
  strip_tac >>
  qabbrev_tac `ops = MAP (\i. i.inst_opcode) chunk` >>
  `LENGTH ops = LENGTH chunk /\ (EL j chunk).inst_opcode = EL j ops` by
    simp[Abbr `ops`, EL_MAP] >>
  `EL 15 ops = DALLOCA /\ EVERY (\op. op <> DALLOCA) (TAKE 15 ops) /\
    EVERY (\op. op <> DALLOCA) (DROP 16 ops)` by simp[] >>
  qpat_x_assum `ops = _` kall_tac >>
  asm_rewrite_tac [] >> reverse eq_tac
  >- (disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  strip_tac >> CCONTR_TAC >>
  Cases_on `j < 15`
  >- (qpat_x_assum `EVERY _ (TAKE 15 ops)`
        (mp_tac o Q.SPEC `j` o REWRITE_RULE [EVERY_EL]) >>
      simp[EL_TAKE, LENGTH_TAKE_EQ] >> decide_tac) >>
  qpat_x_assum `EVERY _ (DROP 16 ops)`
    (mp_tac o Q.SPEC `j - 16` o REWRITE_RULE [EVERY_EL]) >>
  `j - 16 + 16 = j /\ j - 16 < LENGTH ops - 16` by decide_tac >>
  simp[LENGTH_DROP, EL_DROP]
QED

Theorem dalloca_windows_external_inf_return:
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
  is_bytestring_type bt ==>
  preserves_dalloca_windows window
    (compile_external_inf_return val_op
      (type_to_abi_enc_info ce.ce_struct_fields ce (TupleT [bt])))
Proof
  rw[preserves_dalloca_windows_def] >>
  `?n. bt = BaseT (BytesT (Dynamic n)) \/ bt = BaseT (StringT n)` by
    (Cases_on `bt` >> fs[oneline is_bytestring_type_def] >>
     Cases_on `b` >> fs[oneline is_bytestring_type_def] >>
     rename1 `?n. bd = Dynamic n` >> Cases_on `bd` >> fs[oneline is_bytestring_type_def]) >>
  drule_at (Pat `compile_external_inf_return _ _ _ = _`) compile_external_inf_return_chunk >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  fs[compiler_dalloca_windows_def] >> irule dalloca_windows_append >> simp[] >>
  rewrite_tac[dalloca_windows_def] >> gen_tac >> strip_tac >>
  qexistsl_tac [`[]`, `chunk`, `[]`, `j`] >> simp[] >>
  first_x_assum irule >> rewrite_tac[inf_return_dalloca_chunk_def] >>
  map_every qexists_tac [`val_op`, `bt`, `n`, `ce`, `st`, `st'`, `()`] >>
  simp[DROP_LENGTH_APPEND] >>
  metis_tac[inf_return_chunk_index]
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

Theorem peak_target_region_alloc_all_accepted:
  (!chunk k. window chunk k) /\ compile_state_ok a ==>
  peak_target_region_step window {} {} a (SND (compile_alloc_dynamic sz a))
Proof
  strip_tac >> Cases_on `compile_alloc_dynamic sz a` >> simp[] >>
  drule_all peak_alloc_append >> strip_tac >>
  `added_labels a r = []` by fs[peak_single_append_def, added_labels_def, all_blocks_def] >>
  simp[peak_target_region_step_def, peak_target_emit_from_strong] >> strip_tac >>
  conj_tac >> rpt gen_tac >> strip_tac >>
  drule_all peak_single_append_position >> strip_tac
  >- (disj1_tac >> rw[peak_local_window_def] >>
      qexistsl_tac [`[]`, `bb.bb_instructions`, `[]`, `LENGTH a.cs_current_insts`] >>
      fs[peak_new_position_def]) >>
  fs[mk_inst_def]
QED

Theorem peak_target_region_external_inf_return:
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
  (?n. bt = BaseT (BytesT (Dynamic n)) \/ bt = BaseT (StringT n)) /\
  compile_state_ok sa /\
  compile_external_inf_return val_op
    (type_to_abi_enc_info ce.ce_struct_fields ce (TupleT [bt])) sa = (x,sr) ==>
  peak_target_region_step window allowed {} sa sr
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all compile_external_inf_return_chunk >> strip_tac >>
  `EVERY (\i. extend_window_targets i = [] /\ i.inst_opcode <> SETFMP) chunk` by
    (`EVERY (\opc. ~MEM opc [JMP; JNZ; DJMP; SETFMP]) (MAP (\i. i.inst_opcode) chunk)` by simp[] >>
     fs[EVERY_MAP, EVERY_MEM] >> rpt strip_tac >>
     first_x_assum drule >> strip_tac >> Cases_on `i.inst_opcode` >>
     fs[loweringCallBudgetHistoryTheory.extend_window_targets_def, get_successors_def]) >>
  `added_labels sa sr = [] /\ added_insts sa sr = chunk` by
    (simp[added_labels_def, added_insts_def, state_insts_def, all_blocks_def] >>
     simp[DROP_APPEND]) >>
  `peak_target_emit_step allowed sa sr` by
    (simp[peak_target_emit_step_def, compile_state_ok_def, bound_labels_def,
          cs_extends_same_block, rich_listTheory.IS_PREFIX_APPEND, EVERY_MEM] >>
     fs[EVERY_MEM, compile_state_ok_def, bound_labels_def]) >>
  `!k. k < LENGTH chunk /\ (EL k chunk).inst_opcode = DALLOCA ==> window chunk k` by
    (rpt strip_tac >> first_x_assum irule >> rewrite_tac[inf_return_dalloca_chunk_def] >>
     qpat_x_assum `?n. _` strip_assume_tac >>
     map_every qexists_tac [`val_op`, `bt`, `n`, `ce`, `sa`, `sr`, `x`] >>
     fs[DROP_LENGTH_APPEND] >> metis_tac[inf_return_chunk_index]) >>
  simp[peak_target_region_step_def] >> strip_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >> disj1_tac >>
      qpat_x_assum `peak_new_position _ _ _ _` mp_tac >>
      simp[peak_new_position_def, all_blocks_def] >> strip_tac >>
      qpat_x_assum `bb = _` SUBST_ALL_TAC >>
      fs[peak_local_window_def, EL_APPEND_EQN] >>
      `~(j < LENGTH sa.cs_current_insts)` by decide_tac >> fs[] >>
      `j - LENGTH sa.cs_current_insts < LENGTH chunk` by decide_tac >>
      `window chunk (j - LENGTH sa.cs_current_insts)` by (first_x_assum irule >> simp[]) >>
      qexistsl_tac [`sa.cs_current_insts`, `chunk`, `[]`, `j - LENGTH sa.cs_current_insts`] >>
      simp[] >> decide_tac) >>
  rpt gen_tac >> strip_tac >>
  `cs_extends sa sr /\ compile_state_ok sr` by fs[peak_target_emit_step_def] >>
  drule_all peak_new_position_added >> simp[] >> fs[EVERY_MEM] >> metis_tac[]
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

Theorem peak_target_restore_transport_interior[local]:
  peak_restore_region a b b0 i mids bk j /\ compile_state_ok b /\
  peak_target_emit_step allowed b c /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) ==>
  ?b0' bk' p q.
    peak_restore_region a c b0' i mids bk' j /\
    MEM b0' (all_blocks c) /\ MEM bk' (all_blocks c) /\
    b0'.bb_label = b0.bb_label /\ bk'.bb_label = bk.bb_label /\
    b0'.bb_instructions = b0.bb_instructions ++ p /\
    bk'.bb_instructions = bk.bb_instructions ++ q /\
    inl_restore_interior b0' i mids bk' j = inl_restore_interior b0 i mids bk j
Proof
  strip_tac >> drule_all peak_target_restore_transport >> strip_tac >>
  qexistsl_tac [`b0'`, `bk'`, `p`, `q`] >> asm_simp_tac bool_ss [] >>
  `compile_state_ok c /\ cs_extends b c` by fs[peak_target_emit_step_def] >>
  `i < LENGTH b0.bb_instructions /\ j < LENGTH bk.bb_instructions /\
    MEM b0 (all_blocks b) /\ MEM bk (all_blocks b)` by
    fs[peak_restore_region_def, loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  Cases_on `b0 = bk`
  >- (`b0' = bk'` by metis_tac[peak_blocks_same_label] >>
      fs[inl_restore_interior_def, DROP_APPEND] >>
      `j - SUC i <= LENGTH bk.bb_instructions - SUC i` by decide_tac >>
      simp[TAKE_APPEND1]) >>
  `MEM b0 b.cs_blocks` by fs[peak_restore_region_def] >>
  `b0' = b0 /\ b0' <> bk'` by
    metis_tac[peak_finished_blocks_extend, peak_finished_block_in_stream, peak_blocks_same_label] >>
  `j <= LENGTH bk.bb_instructions` by decide_tac >>
  gvs[inl_restore_interior_def, TAKE_APPEND1]
QED

(* The attached fact is indexed by the allocation and restore instructions.
   Appending to either endpoint block leaves these instructions unchanged. *)
val target_restore_witnesses = ``
  \witness allowed st st'.
    (EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
       (extend_window_targets i)) (state_insts st) /\
     (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future st.cs_next_label)) ==>
    !bk r. peak_new_position st st' bk r /\
      (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 a mids. peak_restore_region st st' b0 a mids bk r /\
        peak_new_position st st' b0 a /\
        witness (EL a b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 a mids bk r)
          (EL r bk.bb_instructions)
``;

Theorem peak_target_region_step_compose_with_restore:
  peak_target_region_step window allowed binds a b /\
  peak_target_region_step window allowed binds b c /\
  ^target_restore_witnesses (witness a b) allowed a b /\
  ^target_restore_witnesses (witness b c) allowed b c /\
  (!ai inside ri. witness a b ai inside ri \/ witness b c ai inside ri ==> witness a c ai inside ri) ==>
  peak_target_region_step window allowed binds a c /\
  ^target_restore_witnesses (witness a c) allowed a c
Proof
  strip_tac >>
  `peak_target_emit_step allowed a b /\ peak_target_emit_step allowed b c` by
    fs[peak_target_region_step_def] >>
  `cs_extends a b /\ cs_extends b c /\ compile_state_ok b /\ compile_state_ok c /\
   a.cs_next_label <= b.cs_next_label /\ b.cs_next_label <= c.cs_next_label` by
    fs[peak_target_emit_step_def] >>
  `^target_restore_witnesses (witness a c) allowed a c` by
    (simp_tac bool_ss [] >> strip_tac >>
     drule_all peak_target_guard >> strip_tac >>
     qpat_x_assum `^target_restore_witnesses (witness a b) allowed a b`
       mp_tac >>
     qpat_x_assum `^target_restore_witnesses (witness b c) allowed b c`
       mp_tac >>
     asm_simp_tac bool_ss [] >> rpt strip_tac >>
     Cases_on `peak_new_position b c bk r`
     >- (qpat_x_assum `!x i. peak_new_position b c x i /\ _ ==> _`
           (qspecl_then [`bk`, `r`] mp_tac) >> simp[] >> strip_tac >>
         qexistsl_tac [`b0`, `a'`, `mids`] >>
         metis_tac[peak_restore_region_weaken_input, peak_new_position_lift_later]) >>
     drule_all peak_new_position_split >> strip_tac >>
     `(EL r old.bb_instructions).inst_opcode = SETFMP` by metis_tac[] >>
     qpat_x_assum `!x i. peak_new_position a b x i /\ _ ==> _`
       (qspecl_then [`old`, `r`] mp_tac) >> simp[] >> strip_tac >>
     drule_all peak_target_restore_transport_interior >> strip_tac >>
     `bk = bk'` by metis_tac[peak_new_position_data, peak_blocks_same_label] >>
     `a' < LENGTH b0.bb_instructions` by metis_tac[peak_new_position_data] >>
     qexistsl_tac [`b0'`, `a'`, `mids`] >> gvs[EL_APPEND1] >>
     metis_tac[peak_new_position_lift_old]) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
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
  rpt strip_tac >>
  qpat_x_assum `!bk r. peak_new_position a c bk r /\ _ ==> _` drule_all >>
  metis_tac[]
QED

Theorem peak_target_region_step_compose:
  peak_target_region_step window allowed binds a b /\
  peak_target_region_step window allowed binds b c ==>
  peak_target_region_step window allowed binds a c
Proof
  mp_tac (Q.INST [`witness` |-> `\_ _ _ _ _. T`]
    peak_target_region_step_compose_with_restore) >>
  simp[peak_target_region_step_def] >> metis_tac[]
QED

val compile_extend_run = ``
  \first last ai (inside:instruction list) ri.
    ?ce dst loc elem cap src_ty src_vv st st'.
      cs_extends first st /\ cs_extends st st' /\ cs_extends st' last /\
      compile_state_ok st /\
      compile_extend_array ce dst loc elem cap src_ty src_vv st = ((),st') /\
      MEM ai (added_insts st st') /\ MEM ri (added_insts st st')
``;

Overload peak_region_with_extend_runs =
  ``\window allowed binds st st'.
    peak_target_region_step window allowed binds st st' /\
    ^target_restore_witnesses (^compile_extend_run st st') allowed st st'``

Overload peak_scoped_extend_run =
  ``\mods first last ai inside ri.
    ?ce dst loc elem cap src_ty src_vv es es'.
      cs_extends first es /\ cs_extends es es' /\ cs_extends es' last /\
      first.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= last.cs_next_var /\
      compile_state_ok es /\ shape_state es /\ cenv_shape_mode_ok (K T) F es ce /\
      plain_operand (not_fresh_at es) es dst /\
      value_shape_ok (not_fresh_at es) es src_vv /\
      ce.ce_struct_fields = make_struct_fields_map_mods mods /\
      compile_extend_array ce dst loc elem cap src_ty src_vv es = ((),es') /\
      MEM ai (added_insts es es') /\ MEM ri (added_insts es es') /\
      (?prefix. added_insts es es' = prefix ++ [ai] ++ inside ++ [ri]) /\
      EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
        (added_insts es' last)``

Theorem peak_scoped_extend_run_weaken_start:
  cs_extends a b /\ a.cs_next_var <= b.cs_next_var /\
  peak_scoped_extend_run mods b c ai inside ri ==> peak_scoped_extend_run mods a c ai inside ri
Proof
  simp_tac bool_ss [] >> strip_tac >>
  rename1 `compile_extend_array ce dst loc elem cap src_ty src_vv es = ((),es')` >>
  qexistsl_tac [`ce`, `dst`, `loc`, `elem`, `cap`, `src_ty`, `src_vv`, `es`, `es'`] >>
  asm_simp_tac bool_ss [] >> metis_tac[cs_extends_trans, LESS_EQ_TRANS]
QED

Theorem peak_scoped_extend_run_append:
  cs_extends b c /\ b.cs_next_var <= c.cs_next_var /\
  (!es es'. a.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= b.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts b c)) /\
  peak_scoped_extend_run mods a b ai inside ri ==> peak_scoped_extend_run mods a c ai inside ri
Proof
  simp_tac bool_ss [] >> strip_tac >>
  rename1 `compile_extend_array ce dst loc elem cap src_ty src_vv es = ((),es')` >>
  qexistsl_tac [`ce`, `dst`, `loc`, `elem`, `cap`, `src_ty`, `src_vv`, `es`, `es'`] >>
  drule_all_then SUBST1_TAC compilerInstructionSuffixTheory.added_insts_append >>
  asm_simp_tac bool_ss [EVERY_APPEND] >> metis_tac[cs_extends_trans, LESS_EQ_TRANS]
QED

Overload peak_region_with_scoped_extend_runs =
  ``\mods window allowed binds st st'.
    peak_target_region_step window allowed binds st st' /\
    ^target_restore_witnesses (peak_scoped_extend_run mods st st') allowed st st'``

Theorem peak_target_region_step_compose_scoped_extend_runs:
  peak_region_with_scoped_extend_runs mods w t p a b /\
  peak_region_with_scoped_extend_runs mods w t p b c /\
  a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var /\
  (!es es'. a.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= b.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts b c)) ==>
  peak_region_with_scoped_extend_runs mods w t p a c
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `cs_extends a b /\ cs_extends b c` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  irule (SIMP_RULE bool_ss [] (Q.INST [`witness` |-> `peak_scoped_extend_run mods`]
    peak_target_region_step_compose_with_restore)) >>
  qexists_tac `b` >> asm_simp_tac bool_ss [] >>
  rpt gen_tac >> disch_then (DISJ_CASES_THEN assume_tac)
  >- (irule (SIMP_RULE bool_ss [] peak_scoped_extend_run_append) >>
      qexists_tac `b` >> asm_simp_tac bool_ss []) >>
  irule (SIMP_RULE bool_ss [] peak_scoped_extend_run_weaken_start) >>
  qexists_tac `b` >> asm_simp_tac bool_ss []
QED

Theorem peak_target_scoped_runs_after_plain_prefix:
  peak_target_region_step w t p a c /\
  peak_target_emit_step t a b /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b) /\
  a.cs_next_var <= b.cs_next_var /\
  peak_region_with_scoped_extend_runs mods w more binds b c /\
  (!lbl. lbl IN more /\ lbl NOTIN t ==>
      lbl NOTIN compiler_labels_future b.cs_next_label) ==>
  peak_region_with_scoped_extend_runs mods w t p a c
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  `cs_extends a b /\ cs_extends b c /\ compile_state_ok b /\ compile_state_ok c /\
   a.cs_next_label <= b.cs_next_label` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  drule_all peak_target_guard >> simp_tac bool_ss [] >> strip_tac >>
  `(!lbl. lbl IN more ==> lbl NOTIN compiler_labels_future b.cs_next_label)` by
    metis_tac[] >>
  `peak_new_position b c bk r` by
    (CCONTR_TAC >> drule_all peak_new_position_split >> strip_tac >>
     drule_all_then assume_tac peak_new_position_added >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `_ ==> !bk r. peak_new_position b c bk r /\ _ ==> _`
    mp_tac >> impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then drule_all >>
  disch_then (qx_choose_then `b0` (qx_choose_then `i` (qx_choose_then `mids`
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac))))) >>
  qexistsl_tac [`b0`, `i`, `mids`] >>
  conj_tac >- metis_tac[peak_restore_region_weaken_input] >>
  conj_tac >- metis_tac[peak_new_position_lift_later] >>
  irule (SIMP_RULE bool_ss [] peak_scoped_extend_run_weaken_start) >>
  qexists_tac `b` >> asm_simp_tac bool_ss []
QED

Theorem peak_target_region_step_compose_extend_runs:
  peak_target_region_step window allowed binds a b /\
  peak_target_region_step window allowed binds b c /\
  ^target_restore_witnesses (^compile_extend_run a b) allowed a b /\
  ^target_restore_witnesses (^compile_extend_run b c) allowed b c ==>
  peak_target_region_step window allowed binds a c /\
  ^target_restore_witnesses (^compile_extend_run a c) allowed a c
Proof
  strip_tac >>
  `cs_extends a b /\ cs_extends b c` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  irule (Q.INST [`witness` |-> `^compile_extend_run`]
    peak_target_region_step_compose_with_restore) >>
  qexists_tac `b` >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss [] >>
  rpt strip_tac >>
  qexistsl_tac [`ce`, `dst`, `loc`, `elem`, `cap`, `src_ty`, `src_vv`, `st`, `st'`] >>
  simp[] >> irule cs_extends_trans >> goal_assum drule >> simp[]
QED

Theorem peak_target_region_step_no_restore_with_witness:
  peak_target_region_step window allowed binds st st' /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts st st') ==>
  ^target_restore_witnesses witness allowed st st'
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  `cs_extends st st' /\ compile_state_ok st'` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  drule_all_then assume_tac peak_new_position_added >>
  qpat_x_assum `EVERY _ (added_insts _ _)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> simp[]
QED

Theorem peak_target_region_step_no_restore_runs =
  BETA_RULE (Q.INST [`witness` |-> `^compile_extend_run st st'`]
    peak_target_region_step_no_restore_with_witness)

Theorem peak_target_region_step_no_restore_scoped_runs =
  BETA_RULE (Q.INST [`witness` |-> `peak_scoped_extend_run mods st st'`]
    peak_target_region_step_no_restore_with_witness)


(* The concrete extend call attaches its run before generic composition
   enlarges the enclosing statement's instruction slice. *)
Theorem peak_compile_extend_array_step_with_run:
  compile_state_ok st /\
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') ==>
  peak_target_region_step window {} {} st st' /\
  ^target_restore_witnesses (^compile_extend_run st st') {} st st'
Proof
  strip_tac >>
  `peak_target_region_step window {} {} st st'` by
    (irule peak_target_region_step_from_open >>
     metis_tac[peak_compile_extend_array_step, peak_region_step_open_empty]) >>
  simp_tac bool_ss [] >> simp[] >> rpt strip_tac >>
  `cs_extends st st' /\ compile_state_ok st'` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  fs[peak_target_region_step_def] >>
  qpat_x_assum `!bk r. peak_new_position st st' bk r /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==> _` drule_all >>
  strip_tac >> qexistsl_tac [`b0`, `a`, `mids`] >> simp[] >>
  `MEM (EL a b0.bb_instructions) (added_insts st st') /\
   MEM (EL r bk.bb_instructions) (added_insts st st')` by
    metis_tac[peak_new_position_added] >>
  qexistsl_tac [`cenv`, `dst`, `loc`, `elem`, `cap`, `src_ty`, `src_vv`, `st`, `st'`] >>
  simp[cs_extends_refl]
QED


Theorem peak_compile_extend_array_region_scoped:
  compile_state_ok a /\ shape_state a /\ cenv_shape_mode_ok (K T) F a ce /\
  plain_operand (K T) a dst /\ value_shape_ok (K T) a vv /\
  ce.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
  a.cs_next_var <= b.cs_next_var /\
  compile_extend_array ce dst loc elem cap sty vv a = ((),b) ==>
  peak_region_with_scoped_extend_runs mods w {} {} a b
Proof
  strip_tac >>
  `peak_target_region_step w {} {} a b` by
    (mp_tac (Q.INST [`st` |-> `a`, `st'` |-> `b`, `cenv` |-> `ce`,
      `src_ty` |-> `sty`, `src_vv` |-> `vv`, `window` |-> `w`] peak_compile_extend_array_step_with_run) >>
     simp_tac bool_ss [] >> asm_simp_tac bool_ss []) >>
  simp_tac bool_ss [] >> conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
  drule_all_then (qx_choosel_then [`opening`,`pos`,`mids`,`closing`,`last_pos`,`prefix`]
    strip_assume_tac) peak_extend_ordered_window >>
  `bk = closing /\ r = last_pos` by metis_tac[] >>
  `cs_extends a b /\ compile_state_ok b` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  qexistsl_tac [`opening`,`pos`,`mids`] >> asm_simp_tac bool_ss [] >>
  `MEM (EL pos opening.bb_instructions) (added_insts a b) /\
   MEM (EL r bk.bb_instructions) (added_insts a b)` by metis_tac[peak_new_position_added] >>
  qexistsl_tac [`ce`,`dst`,`loc`,`elem`,`cap`,`sty`,`vv`,`a`,`b`] >>
  simp[cs_extends_refl, added_insts_def, DROP_LENGTH_TOO_LONG] >>
  Cases_on `vv` >> gvs[value_shape_ok_def, plain_operand_def, EVERY_MEM] >>
  rpt strip_tac >> qpat_assum `!e. MEM e p.ptr_refs ==> _` drule >> simp[]
QED

Theorem peak_target_region_step_fresh_label_scope_with_restore:
  compile_state_ok st /\ fresh_label suffix st = (lbl,mid) /\
  peak_target_region_step window (lbl INSERT allowed) (lbl INSERT binds) mid fin /\
  ^target_restore_witnesses (witness mid fin) (lbl INSERT allowed) mid fin /\
  (!ai inside ri. witness mid fin ai inside ri ==> witness st fin ai inside ri) ==>
  peak_target_region_step window allowed binds st fin /\
  ^target_restore_witnesses (witness st fin) allowed st fin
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
  `EVERY (\i. EVERY (\l. l NOTIN compiler_labels_future st.cs_next_label)
        (extend_window_targets i)) (state_insts st) /\
    (!l. l IN allowed ==> l NOTIN compiler_labels_future st.cs_next_label) ==>
    ^target_restore_witnesses (witness st fin) allowed st fin /\
    (!bb j. peak_new_position st fin bb j /\
        (EL j bb.bb_instructions).inst_opcode = DALLOCA ==>
      peak_local_window window bb j \/ (?mids bk r. peak_restore_region st fin bb j mids bk r))`
    by
    (strip_tac >>
     `EVERY (\i. EVERY (\l. l NOTIN compiler_labels_future mid.cs_next_label)
          (extend_window_targets i)) (state_insts mid) /\
       (!l. l IN lbl INSERT allowed ==> l NOTIN compiler_labels_future mid.cs_next_label)` by
       (drule_all peak_target_guard >> fs[IN_DIFF] >> metis_tac[]) >>
     fs[peak_target_region_step_def] >>
     metis_tac[peak_restore_region_weaken_input]) >>
  fs[peak_target_region_step_def] >> metis_tac[]
QED

Theorem peak_target_region_step_fresh_label_scope:
  compile_state_ok st /\ fresh_label suffix st = (lbl,mid) /\
  peak_target_region_step window (lbl INSERT allowed) (lbl INSERT binds) mid fin ==>
  peak_target_region_step window allowed binds st fin
Proof
  mp_tac (Q.INST [`witness` |-> `\_ _ _ _ _. T`]
    peak_target_region_step_fresh_label_scope_with_restore) >>
  simp[peak_target_region_step_def] >> metis_tac[]
QED

Theorem peak_target_region_fresh_label_extend_runs:
  compile_state_ok st /\ fresh_label suffix st = (lbl,mid) /\
  peak_region_with_extend_runs window (lbl INSERT allowed) (lbl INSERT binds) mid fin ==>
  peak_region_with_extend_runs window allowed binds st fin
Proof
  strip_tac >>
  `cs_extends st mid` by
    metis_tac[peak_emit_step_fresh_label, peak_emit_step_def] >>
  irule (Q.INST [`witness` |-> `^compile_extend_run`]
    peak_target_region_step_fresh_label_scope_with_restore) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`lbl`, `mid`, `suffix`] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss [] >>
  rpt strip_tac >>
  rename1 `compile_extend_array ce dst loc elem cap src_ty src_vv lo = ((),hi)` >>
  qexistsl_tac [`ce`, `dst`, `loc`, `elem`, `cap`, `src_ty`, `src_vv`, `lo`, `hi`] >>
  simp[] >> irule cs_extends_trans >> goal_assum drule >> simp[]
QED

Theorem peak_target_region_bind_extend_runs:
  peak_region_with_extend_runs window allowed binds st (SND (m st)) /\
  (!x s. compile_state_ok s ==>
    peak_region_with_extend_runs window allowed binds s (SND (f x s))) ==>
  peak_region_with_extend_runs window allowed binds st (SND (comp_bind m f st))
Proof
  Cases_on `m st` >> simp[comp_bind_def] >> strip_tac >>
  rename1 `m st = (v,mid)` >>
  `compile_state_ok mid` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  qpat_x_assum `!x s. compile_state_ok s ==> _` (qspecl_then [`v`, `mid`] mp_tac) >> simp_tac (srw_ss()) [] >>
  strip_tac >> irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_extend_runs) >>
  qexists_tac `mid` >> simp[]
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

Theorem peak_target_region_mono_scoped_runs:
  allowed SUBSET more /\ binds SUBSET pending /\
  peak_region_with_scoped_extend_runs mods w allowed binds a b ==>
  peak_region_with_scoped_extend_runs mods w more pending a b
Proof
  simp_tac bool_ss [] >> strip_tac >> conj_tac
  >- metis_tac[peak_target_region_mono] >>
  rpt strip_tac >> first_x_assum irule >> fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem peak_target_region_mono_extend_runs:
  allowed SUBSET more /\ binds SUBSET binds' /\
  peak_region_with_extend_runs window allowed binds a b ==>
  peak_region_with_extend_runs window more binds' a b
Proof
  simp_tac bool_ss [] >> strip_tac >> conj_tac
  >- metis_tac[peak_target_region_mono] >>
  rpt strip_tac >> first_x_assum irule >> fs[SUBSET_DEF] >> metis_tac[]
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
