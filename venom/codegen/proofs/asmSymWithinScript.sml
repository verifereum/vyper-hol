(*
 * Bounded assembly runs against bounded symbolic runs
 *
 * The sufficient-gas proof bounds a concrete assembly run (asm_run_bounded:
 * it ends within N steps, each step touching memory below H). The finalizer
 * preserves the symbolic bound through asm_refines_within. This theory
 * moves the bound between concrete and symbolic runs.
 *
 * TOP-LEVEL:
 *   sym_gas_ok             - asm_inst_gas_ok on a symbolic stack
 *   asm_refines_run_bounded - refinement preserves the concrete run bound
 *)

Theory asmSymWithin
Ancestors
  asmSymSemWithin
  asmSymBridge asmDataEnv asmRunBounded asmSymSem asmSem list
  asmSymModeOwn asmSymOwnCode asmSymOwnStep asmSpliceOwn codegenSymRel
  asmRefinesWithin fnPlanPlaceRevertPostamble asmSymTable codeJumpMap codegenSymStaticAt

(* A symbolic value as the word asm_inst_gas_ok reads; label values are
   never a memory operand of a step that doesn't go wrong, so their word
   doesn't matter. *)
Definition sval_word_def:
  sval_word (Val w) = w ∧
  sval_word (Lab _ _) = (0w : bytes32)
End

Definition sym_gas_ok_def:
  sym_gas_ok H inst stk ⇔ asm_inst_gas_ok H inst (MAP sval_word stk)
End

Theorem map_sval_word[local]:
  ∀stk stk'. MAP sval_val stk = MAP sval_val stk' ⇒
             MAP sval_word stk = MAP sval_word stk'
Proof
  Induct >> Cases_on `stk'` >> simp[] >> rpt strip_tac >> res_tac >>
  Cases_on `h` >> Cases_on `h'` >> gvs[sval_val_def, sval_word_def]
QED

Theorem sym_within_ok_gas:
  sym_within_ok (sym_gas_ok H) (λi. F)
Proof
  simp[sym_within_ok_def, sym_gas_ok_def] >> rpt strip_tac
  >- (rename1 `asm_plain_inst inst` >> Cases_on `inst` >>
      gvs[asm_plain_inst_def, asm_inst_gas_ok_def, asm_mem_ranges_def]) >>
  metis_tac[map_sval_word]
QED

(* ===== One step: the memory operands are words ===== *)

Theorem sval_conc_vals[local]:
  ∀ws cs. LIST_REL (λsv w. sval_conc lo sv = SOME w) (MAP Val ws) cs ⇔
          cs = ws
Proof
  Induct >> Cases_on `cs` >> simp[sval_conc_def] >> metis_tac[]
QED

Theorem opt_mmap_vals[local]:
  ∀stk args. OPT_MMAP sval_val stk = SOME args ⇒ stk = MAP Val args
Proof
  Induct >> simp[] >> Cases >> simp[sval_val_def] >> rpt strip_tac >>
  Cases_on `OPT_MMAP sval_val stk` >> gvs[] >> metis_tac[]
QED

Theorem mem_ranges_prefix[local]:
  LENGTH args = asm_op_arity name ⇒
  asm_mem_ranges (AsmOp name) (args ++ r1) =
  asm_mem_ranges (AsmOp name) (args ++ r2)
Proof
  rw[asm_mem_ranges_def] >>
  qpat_x_assum `LENGTH args = _` (mp_tac o CONV_RULE (RAND_CONV EVAL)) >>
  simp[LENGTH_EQ_NUM_compute] >> rw[] >> simp[]
QED

Theorem concrete_mem_ranges[local]:
  LIST_REL (λsv w. sval_conc lo sv = SOME w) ss.sym_stack cstk ∧
  (∀e. sym_step_concrete name ss ≠ SymError e) ∧
  (∀m. sym_step_concrete name ss ≠ SymBad m) ⇒
  asm_mem_ranges (AsmOp name) (MAP sval_word ss.sym_stack) =
  asm_mem_ranges (AsmOp name) cstk
Proof
  simp[sym_step_concrete_def] >> strip_tac >>
  Cases_on `LENGTH ss.sym_stack < asm_op_arity name` >> gvs[] >>
  Cases_on `OPT_MMAP sval_val (TAKE (asm_op_arity name) ss.sym_stack)` >>
  gvs[] >>
  drule opt_mmap_vals >> strip_tac >>
  `LENGTH x = asm_op_arity name`
    by metis_tac[LENGTH_TAKE, LENGTH_MAP, arithmeticTheory.NOT_LESS] >>
  `ss.sym_stack = MAP Val x ++ DROP (asm_op_arity name) ss.sym_stack`
    by metis_tac[TAKE_DROP] >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >> pop_assum SUBST1_TAC >>
  simp[LIST_REL_SPLIT1, PULL_EXISTS, sval_conc_vals] >> rpt strip_tac >>
  simp[MAP_MAP_o, combinTheory.o_DEF, sval_word_def] >>
  irule mem_ranges_prefix >> simp[]
QED

Theorem concrete_head_val[local]:
  0 < asm_op_arity name ∧
  (∀e. sym_step_concrete name ss ≠ SymError e) ∧
  (∀m. sym_step_concrete name ss ≠ SymBad m) ⇒
  ∃w t. ss.sym_stack = Val w :: t
Proof
  simp[sym_step_concrete_def] >> strip_tac >>
  Cases_on `LENGTH ss.sym_stack < asm_op_arity name` >> gvs[] >>
  Cases_on `ss.sym_stack` >> gvs[] >>
  Cases_on `asm_op_arity name` >> gvs[TAKE_def] >>
  Cases_on `h` >> gvs[sval_val_def]
QED

Theorem sym_mload_shape[local]:
  (∀e. sym_mload ss ≠ SymError e) ∧ (∀m. sym_mload ss ≠ SymBad m) ⇒
  ∃w t. ss.sym_stack = Val w :: t
Proof
  strip_tac >> spose_not_then assume_tac >>
  `sym_mload ss = sym_step_concrete "MLOAD" ss`
    by (simp[sym_mload_def] >> qpat_x_assum `∀w t. _` mp_tac >>
        Cases_on `ss.sym_stack` >> simp[] >> Cases_on `h` >> simp[]) >>
  `0 < asm_op_arity "MLOAD"` by EVAL_TAC >>
  metis_tac[concrete_head_val]
QED

Theorem sym_mstore_shape[local]:
  (∀e. sym_mstore ss ≠ SymError e) ∧ (∀m. sym_mstore ss ≠ SymBad m) ⇒
  ∃w t. ss.sym_stack = Val w :: t
Proof
  strip_tac >> spose_not_then assume_tac >>
  `sym_mstore ss = sym_step_concrete "MSTORE" ss`
    by (simp[sym_mstore_def] >> qpat_x_assum `∀w t. _` mp_tac >>
        Cases_on `ss.sym_stack` >> simp[] >> Cases_on `h` >> simp[] >>
        BasicProvers.every_case_tac >> simp[]) >>
  `0 < asm_op_arity "MSTORE"` by EVAL_TAC >>
  metis_tac[concrete_head_val]
QED

Theorem sym_codecopy_shape[local]:
  (∀e. sym_codecopy p env ss ≠ SymError e) ∧
  (∀m. sym_codecopy p env ss ≠ SymBad m) ⇒
  ∃dst l d sz t. ss.sym_stack = Val dst :: Lab l d :: Val sz :: t
Proof
  simp[sym_codecopy_def] >> BasicProvers.every_case_tac >> fs[]
QED

(* A step that neither errs nor misuses a label reads every memory operand
   as a word, so its memory ranges are the concrete step's. *)
Theorem sym_step_mem_ranges[local]:
  LIST_REL (λsv w. sval_conc lo sv = SOME w) ss.sym_stack cstk ∧
  (∀e. sym_step p env inst ss ≠ SymError e) ∧
  (∀m. sym_step p env inst ss ≠ SymBad m) ⇒
  asm_mem_ranges inst (MAP sval_word ss.sym_stack) =
  asm_mem_ranges inst cstk
Proof
  strip_tac >> reverse (Cases_on `∃name. inst = AsmOp name`)
  >- (Cases_on `inst` >> gvs[asm_mem_ranges_def]) >>
  gvs[sym_step_def] >>
  Cases_on `name = "MLOAD"`
  >- (gvs[sym_step_op_def] >> drule_all sym_mload_shape >> strip_tac >>
      gvs[LIST_REL_CONS1, sval_conc_def, sval_word_def, asm_mem_ranges_def]) >>
  Cases_on `name = "MSTORE"`
  >- (gvs[sym_step_op_def] >> drule_all sym_mstore_shape >> strip_tac >>
      gvs[LIST_REL_CONS1, sval_conc_def, sval_word_def, asm_mem_ranges_def]) >>
  Cases_on `name = "CODECOPY"`
  >- (gvs[sym_step_op_def] >> drule_all sym_codecopy_shape >> strip_tac >>
      gvs[LIST_REL_CONS1, sval_conc_def, sval_word_def, asm_mem_ranges_def]) >>
  Cases_on `MEM name ["MSTORE8"; "SHA3"; "RETURN"; "REVERT"; "LOG0"; "LOG1";
                      "LOG2"; "LOG3"; "LOG4"; "CALLDATACOPY";
                      "RETURNDATACOPY"; "EXTCODECOPY"; "MCOPY"; "CALL";
                      "STATICCALL"; "DELEGATECALL"; "CREATE"; "CREATE2"]`
  >- (`name ≠ "POP" ∧ name ≠ "JUMP" ∧ name ≠ "JUMPI" ∧ name ≠ "ADD" ∧
       name ≠ "CODESIZE" ∧ ALOOKUP dup_table name = NONE ∧
       ALOOKUP swap_table name = NONE` by (gvs[] >> EVAL_TAC) >>
      `sym_step_op p env name ss = sym_step_concrete name ss`
        by simp[sym_step_op_def] >>
      gvs[] >> irule concrete_mem_ranges >> metis_tac[]) >>
  gvs[asm_mem_ranges_def]
QED

(* The code offset can be a word in own mode. Its stack slot is not a
   memory operand, so only the destination and length need to be words. *)
Theorem sym_codecopy_own_shape[local]:
  (∀e. sym_codecopy_own p env own ss ≠ SymError e) ∧
  (∀m. sym_codecopy_own p env own ss ≠ SymBad m) ⇒
  ∃dst src sz t. ss.sym_stack = Val dst :: src :: Val sz :: t
Proof
  simp[sym_codecopy_own_def] >> BasicProvers.every_case_tac >> fs[]
QED

Theorem sym_step_mem_ranges_own[local]:
  LIST_REL (λsv w. sval_conc lo sv = SOME w) ss.sym_stack cstk ∧
  (∀e. sym_step_own p env own inst ss ≠ SymError e) ∧
  (∀m. sym_step_own p env own inst ss ≠ SymBad m) ⇒
  asm_mem_ranges inst (MAP sval_word ss.sym_stack) =
  asm_mem_ranges inst cstk
Proof
  strip_tac >> Cases_on `inst = AsmOp "CODESIZE"`
  >- simp[asm_mem_ranges_def] >>
  Cases_on `inst = AsmOp "CODECOPY"`
  >- (gvs[sym_step_own_def, sym_step_op_own_def] >>
      drule_all sym_codecopy_own_shape >> strip_tac >>
      gvs[LIST_REL_CONS1, sval_conc_def, sval_word_def, asm_mem_ranges_def]) >>
  `sym_step_own p env own inst ss = sym_step p env inst ss` by
    (Cases_on `inst` >> gvs[sym_step_own_def, sym_step_def, sym_step_op_own_def]) >>
  metis_tac[sym_step_mem_ranges]
QED

Theorem list_cases3[local]:
  ∀l. l = [] ∨ (∃a. l = [a]) ∨ (∃a b. l = [a; b]) ∨
      ∃a b c t. l = a::b::c::t
Proof
  Cases >> simp[] >> Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[]
QED

(* asm_inst_gas_ok reads a stack only through its memory ranges and a
   CREATE's size, which those ranges carry. *)
Theorem gas_ok_ranges[local]:
  LENGTH stk1 = LENGTH stk2 ∧
  asm_mem_ranges inst stk1 = asm_mem_ranges inst stk2 ⇒
  (asm_inst_gas_ok H inst stk1 ⇔ asm_inst_gas_ok H inst stk2)
Proof
  rw[asm_inst_gas_ok_def] >>
  reverse (Cases_on `inst = AsmOp "CREATE" ∨ inst = AsmOp "CREATE2"`)
  >- fs[] >>
  pop_assum strip_assume_tac >> gvs[asm_mem_ranges_def] >>
  qspec_then `stk1` strip_assume_tac list_cases3 >>
  qspec_then `stk2` strip_assume_tac list_cases3 >> gvs[]
QED

(* The step abbreviation agrees with asm_sym_inst_step_mode_at. *)
val _ = Parse.temp_overload_on ("within_step_at", ``\sh allow_own p env own inst ss.
  if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own inst ss
  else if allow_own then sym_step_own p env own inst ss
  else sym_step p env inst ss``);

Theorem sym_gas_ok_conc_mode_at:
  asm_sym_rel_own_at sh lo p env own cs ss /\
  (!e. within_step_at sh allow_own p env own inst ss <> SymError e) /\
  (!m. within_step_at sh allow_own p env own inst ss <> SymBad m) ==>
  (sym_gas_ok H inst ss.sym_stack <=> asm_inst_gas_ok H inst cs.as_stack)
Proof
  strip_tac >>
  `LIST_REL (\sv w. sval_conc lo sv = SOME w) ss.sym_stack cs.as_stack` by
    (Cases_on `sh` >> fs[asm_sym_rel_own_at_def, asm_sym_rel_own_def]) >>
  `LENGTH ss.sym_stack = LENGTH cs.as_stack` by metis_tac[LIST_REL_LENGTH] >>
  simp[sym_gas_ok_def] >> irule gas_ok_ranges >> simp[] >>
  Cases_on `inst = AsmOp "JUMP"` >- simp[asm_mem_ranges_def] >>
  Cases_on `sh` >> Cases_on `allow_own` >> gvs[sym_step_own_tbl_def] >>
  metis_tac[sym_step_mem_ranges, sym_step_mem_ranges_own]
QED

Theorem sym_gas_ok_conc_mode:
  asm_static_wf p ∧ (¬allow_own ⇒ lo = SND (compute_label_offsets p)) ∧
  asm_sym_rel_own lo p env own cs ss ∧
  (∀e. (if allow_own then sym_step_own p env own inst ss
        else sym_step p env inst ss) ≠ SymError e) ∧
  (∀m. (if allow_own then sym_step_own p env own inst ss
        else sym_step p env inst ss) ≠ SymBad m) ⇒
  (sym_gas_ok H inst ss.sym_stack ⇔ asm_inst_gas_ok H inst cs.as_stack)
Proof
  strip_tac >>
  mp_tac (Q.INST [`sh` |-> `ShapeO1`] sym_gas_ok_conc_mode_at) >>
  simp[]
QED

Theorem sym_gas_prefix:
  !lo p env own n a ss H.
    asm_static_wf p /\ code_labels_agree p lo /\
    asm_sym_rel_own lo p env own a (sym_init a) /\
    sym_steps_own p env own n (sym_init a) = SymOK ss /\
    (!m b. m < n /\ asm_steps lo (build_offset_to_pc p) p m a = AsmOK b ==>
       asm_inst_gas_ok H (EL b.as_pc p) b.as_stack) ==>
    !m t. m < n /\ sym_steps_own p env own m (sym_init a) = SymOK t ==>
      t.sym_base.as_pc < LENGTH p /\
      sym_gas_ok H (EL t.sym_base.as_pc p) t.sym_stack
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `?d. n = m + SUC d` by (qexists_tac `n - m - 1` >> decide_tac) >>
  `sym_steps_own p env own (SUC d) t = SymOK ss` by
    (qpat_assum `sym_steps_own p env own n _ = _` mp_tac >>
     qpat_assum `n = m + SUC d` (fn th => REWRITE_TAC [th]) >>
     PURE_ONCE_REWRITE_TAC [sym_steps_own_add] >> simp[]) >>
  `t.sym_base.as_pc < LENGTH p` by
    (CCONTR_TAC >> qpat_assum `sym_steps_own p env own (SUC d) t = _` mp_tac >>
     REWRITE_TAC [sym_steps_own_def] >> simp[]) >>
  `?u. sym_step_own p env own (EL t.sym_base.as_pc p) t = SymOK u` by
    (qpat_assum `sym_steps_own p env own (SUC d) t = _` mp_tac >>
     REWRITE_TAC [sym_steps_own_def] >>
     Cases_on `sym_step_own p env own (EL t.sym_base.as_pc p) t` >> simp[]) >>
  drule_all
    (SIMP_RULE bool_ss [sym_steps_mode_def]
      (Q.INST [`allow_own` |-> `T`] asm_sym_steps_mode_sim)) >>
  disch_then (qx_choose_then `b` strip_assume_tac) >>
  `t.sym_base.as_pc = b.as_pc` by
    (qpat_assum `asm_sym_rel_own lo p env own b t`
       (strip_assume_tac o REWRITE_RULE [asm_sym_rel_own_def]) >>
     qpat_assum `t.sym_base = _` (fn th => simp[th])) >>
  `sym_gas_ok H (EL t.sym_base.as_pc p) t.sym_stack <=>
   asm_inst_gas_ok H (EL t.sym_base.as_pc p) b.as_stack` by
    (match_mp_tac (SIMP_RULE bool_ss [] (Q.INST
       [`allow_own` |-> `T`, `env` |-> `env`, `lo` |-> `lo`,
        `own` |-> `own`, `p` |-> `p`] sym_gas_ok_conc_mode)) >>
     simp[]) >>
  qpat_assum `!m b. _` (qspecl_then [`m`, `b`] mp_tac) >> simp[]
QED

(* ===== Runs ===== *)

(* These abbreviations keep the chosen instruction step and recursive run
   paired without changing either symbolic evaluator. *)
val _ = Parse.temp_overload_on ("within_step", ``\allow_own p env own inst ss.
  if allow_own then sym_step_own p env own inst ss else sym_step p env inst ss``);
val _ = Parse.temp_overload_on ("within_run", ``\allow_own p env own k ss.
  if allow_own then sym_run_own p env own k ss else sym_run p env k ss``);

val _ = Parse.temp_overload_on ("within_run_at", ``\sh allow_own p env own k ss.
  if sh = ShapeO2 /\ allow_own then sym_run_own_tbl p env own k ss
  else if allow_own then sym_run_own p env own k ss
  else sym_run p env k ss``);

Theorem within_run_nonbad_at_step[local]:
  ss.sym_base.as_pc < LENGTH p ∧
  (∀fuel msg. within_run_at sh allow_own p env own fuel ss ≠ SymBad msg) ⇒
  ∀msg. within_step_at sh allow_own p env own (EL ss.sym_base.as_pc p) ss ≠ SymBad msg
Proof
  Cases_on `sh` >> Cases_on `allow_own` >> simp[] >> rpt strip_tac >>
  qpat_x_assum `∀fuel msg. _` (qspecl_then [`SUC 0`, `msg`] mp_tac) >>
  simp[Once sym_run_own_tbl_def, Once sym_run_own_def, Once sym_run_def]
QED

Theorem within_run_nonbad_after_step[local]:
  ss.sym_base.as_pc < LENGTH p ∧
  (∀fuel msg. within_run_at sh allow_own p env own fuel ss ≠ SymBad msg) ∧
  within_step_at sh allow_own p env own (EL ss.sym_base.as_pc p) ss = SymOK ss' ⇒
  ∀fuel msg. within_run_at sh allow_own p env own fuel ss' ≠ SymBad msg
Proof
  Cases_on `sh` >> Cases_on `allow_own` >> simp[] >> rpt strip_tac >>
  qpat_x_assum `∀fuel msg. _` (qspecl_then [`SUC fuel`, `msg`] mp_tac) >>
  simp[Once sym_run_own_tbl_def, Once sym_run_own_def, Once sym_run_def]
QED

Theorem asm_run_bounded_sym_within_mode_at:
  ∀k cs ss.
    asm_static_wf_tbl p ∧ code_jump_map_ok p lo o2pc ∧
    asm_sym_rel_own_at sh lo p env own cs ss ∧
    (∀fuel msg. within_run_at sh allow_own p env own fuel ss ≠ SymBad msg) ∧
    asm_run_bounded lo o2pc p H k cs ⇒
    sym_run_within_for (within_step_at sh allow_own p env own)
      (sym_gas_ok H) (λi. F) p k ss
Proof
  Induct >- simp[asm_run_bounded_def] >>
  rpt gen_tac >> strip_tac >>
  `ss.sym_base.as_pc = cs.as_pc` by
    (Cases_on `sh` >> fs[asm_sym_rel_own_at_def, asm_sym_rel_own_def]) >>
  qpat_x_assum `asm_run_bounded _ _ _ _ _ _` mp_tac >>
  simp[asm_run_bounded_def, sym_run_within_for_def] >>
  strip_tac >>
  `MEM (EL cs.as_pc p) p` by simp[EL_MEM] >>
  `∀msg. within_step_at sh allow_own p env own (EL cs.as_pc p) ss ≠ SymBad msg` by
    (mp_tac within_run_nonbad_at_step >> simp[]) >>
  mp_tac (Q.INST [`ai` |-> `EL cs.as_pc p`] asm_sym_inst_step_mode_at) >>
  (impl_tac >- simp[]) >> disch_then assume_tac >>
  `∀e. within_step_at sh allow_own p env own (EL cs.as_pc p) ss ≠ SymError e` by
    (rpt strip_tac >> gvs[]) >>
  `sym_gas_ok H (EL cs.as_pc p) ss.sym_stack` by
    (mp_tac (Q.INST [`inst` |-> `EL cs.as_pc p`] sym_gas_ok_conc_mode_at) >> simp[]) >>
  simp[] >>
  Cases_on `within_step_at sh allow_own p env own (EL cs.as_pc p) ss` >>
  gvs[] >>
  rename1 `asm_sym_rel_own_at sh lo p env own cs1 ss1` >>
  first_x_assum (qspecl_then [`cs1`, `ss1`] mp_tac) >> simp[] >>
  disch_then irule >>
  mp_tac (Q.INST [`ss'` |-> `ss1`] within_run_nonbad_after_step) >> simp[]
QED

Theorem sym_within_asm_run_bounded_mode_at:
  ∀k cs ss.
    asm_static_wf_tbl p ∧ code_jump_map_ok p lo o2pc ∧
    asm_sym_rel_own_at sh lo p env own cs ss ∧
    sym_run_within_for (within_step_at sh allow_own p env own)
      (sym_gas_ok H) (λi. F) p k ss ⇒
    asm_run_bounded lo o2pc p H k cs
Proof
  Induct >- simp[sym_run_within_for_def] >>
  rpt gen_tac >> strip_tac >>
  `ss.sym_base.as_pc = cs.as_pc` by
    (Cases_on `sh` >> fs[asm_sym_rel_own_at_def, asm_sym_rel_own_def]) >>
  qpat_x_assum `sym_run_within_for _ _ _ _ _ _` mp_tac >>
  simp[asm_run_bounded_def, sym_run_within_for_def] >>
  strip_tac >>
  `MEM (EL cs.as_pc p) p` by simp[EL_MEM] >>
  `(∀e. within_step_at sh allow_own p env own (EL cs.as_pc p) ss ≠ SymError e) ∧
   (∀m. within_step_at sh allow_own p env own (EL cs.as_pc p) ss ≠ SymBad m)` by
    (rpt strip_tac >> gvs[]) >>
  mp_tac (Q.INST [`ai` |-> `EL cs.as_pc p`] asm_sym_inst_step_mode_at) >>
  (impl_tac >- simp[]) >> disch_then assume_tac >>
  `asm_inst_gas_ok H (EL cs.as_pc p) cs.as_stack` by
    (mp_tac (Q.INST [`inst` |-> `EL cs.as_pc p`] sym_gas_ok_conc_mode_at) >> simp[]) >>
  simp[] >>
  Cases_on `within_step_at sh allow_own p env own (EL cs.as_pc p) ss` >>
  gvs[] >>
  first_x_assum irule >> metis_tac[]
QED

Theorem asm_run_bounded_sym_within_mode:
  ∀k cs ss.
    asm_static_wf p ∧ code_labels_agree p lo ∧
    (¬allow_own ⇒ lo = SND (compute_label_offsets p)) ∧
    asm_sym_rel_own lo p env own cs ss ∧
    (∀fuel msg. within_run allow_own p env own fuel ss ≠ SymBad msg) ∧
    asm_run_bounded lo (build_offset_to_pc p) p H k cs ⇒
    sym_run_within_for (within_step allow_own p env own)
      (sym_gas_ok H) (λi. F) p k ss
Proof
  rpt gen_tac >> strip_tac >>
  `code_jump_map_ok p lo (build_offset_to_pc p)` by
    (irule code_jump_map_ok_at_static_wf >> fs[code_labels_agree_def]) >>
  mp_tac (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`]
    asm_run_bounded_sym_within_mode_at) >>
  disch_then (qspecl_then [`k`, `cs`, `ss`] mp_tac) >>
  fs[asm_static_wf_iff_tbl]
QED

Theorem sym_within_asm_run_bounded_mode:
  ∀k cs ss.
    asm_static_wf p ∧ code_labels_agree p lo ∧
    (¬allow_own ⇒ lo = SND (compute_label_offsets p)) ∧
    asm_sym_rel_own lo p env own cs ss ∧
    sym_run_within_for (within_step allow_own p env own)
      (sym_gas_ok H) (λi. F) p k ss ⇒
    asm_run_bounded lo (build_offset_to_pc p) p H k cs
Proof
  rpt gen_tac >> strip_tac >>
  `code_jump_map_ok p lo (build_offset_to_pc p)` by
    (irule code_jump_map_ok_at_static_wf >> fs[code_labels_agree_def]) >>
  mp_tac (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`]
    sym_within_asm_run_bounded_mode_at) >>
  disch_then (qspecl_then [`k`, `cs`, `ss`] mp_tac) >>
  fs[asm_static_wf_iff_tbl]
QED

Theorem asm_run_bounded_sym_within_rel[local]:
  ∀k cs ss.
    asm_static_wf p ∧ asm_sym_rel p env cs ss ∧
    (∀fuel msg. sym_run p env fuel ss ≠ SymBad msg) ∧
    asm_run_bounded (SND (compute_label_offsets p)) (build_offset_to_pc p)
      p H k cs ⇒
    sym_run_within (sym_gas_ok H) (λi. F)
      p env k ss
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `F`, `own` |-> `cs.as_code`,
    `lo` |-> `SND (compute_label_offsets p)`] asm_run_bounded_sym_within_mode) >>
  disch_then (qspecl_then [`k`, `cs`, `ss`] mp_tac) >>
  simp[code_labels_agree_refl, asm_sym_rel_own_canonical] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[GSYM sym_run_within_for_sym_step]
QED

Theorem sym_within_asm_run_bounded_rel[local]:
  ∀k cs ss.
    asm_static_wf p ∧ asm_sym_rel p env cs ss ∧
    sym_run_within (sym_gas_ok H) (λi. F)
      p env k ss ⇒
    asm_run_bounded (SND (compute_label_offsets p)) (build_offset_to_pc p)
      p H k cs
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `F`, `own` |-> `cs.as_code`,
    `lo` |-> `SND (compute_label_offsets p)`] sym_within_asm_run_bounded_mode) >>
  disch_then (qspecl_then [`k`, `cs`, `ss`] mp_tac) >>
  simp[code_labels_agree_refl, asm_sym_rel_own_canonical] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[GSYM sym_run_within_for_sym_step]
QED

(* A bounded concrete run of a label-disciplined program is a
   bounded symbolic run, with the same step count. *)
Theorem asm_run_bounded_sym_within[local]:
  label_disciplined env p s ∧ s.as_pc = 0 ∧
  asm_data_env_ok p env s.as_code ∧
  asm_run_bounded (SND (compute_label_offsets p)) (build_offset_to_pc p)
    p H k s ⇒
  sym_run_within (sym_gas_ok H) (λi. F)
    p env k (sym_init s)
Proof
  rw[label_disciplined_def] >> irule asm_run_bounded_sym_within_rel >>
  simp[] >> qexists_tac `s` >> simp[asm_sym_rel_init]
QED

(* A bounded symbolic run is a bounded concrete one. *)
Theorem sym_within_asm_run_bounded[local]:
  asm_static_wf p ∧ s.as_pc = 0 ∧ asm_data_env_ok p env s.as_code ∧
  sym_run_within (sym_gas_ok H) (λi. F)
    p env k (sym_init s) ⇒
  asm_run_bounded (SND (compute_label_offsets p)) (build_offset_to_pc p)
    p H k s
Proof
  strip_tac >> irule sym_within_asm_run_bounded_rel >>
  simp[] >> qexistsl_tac [`env`, `sym_init s`] >> simp[asm_sym_rel_init]
QED

(* TOP-LEVEL: a bounded concrete run of p gives one of a refinement p' of
   it, c times as long, from the same state with p's code swapped for
   p''s, given that p's run uses its labels only as labels. *)
Theorem asm_refines_run_bounded:
  asm_refines p p' ∧ asm_refines_within p p' ∧ asm_static_wf p ⇒
  ∃c. ∀H k s x.
    label_disciplined (asm_data_env p (assemble p ++ x)) p s ∧
    s.as_pc = 0 ∧ s.as_code = assemble p ++ x ∧
    asm_run_bounded (SND (compute_label_offsets p)) (build_offset_to_pc p)
      p H k s ⇒
    asm_run_bounded (SND (compute_label_offsets p')) (build_offset_to_pc p')
      p' H (c * k) (s with as_code := assemble p' ++ x)
Proof
  strip_tac >> fs[asm_refines_def, asm_refines_within_def] >>
  qexists_tac `c` >> rpt strip_tac >>
  `sym_run_within (sym_gas_ok H) (λi. F) p
     (asm_data_env p (assemble p ++ x)) k (sym_init s)`
    by (irule asm_run_bounded_sym_within >>
        simp[asm_data_env_ok_asm_data_env]) >>
  `sym_run_within (sym_gas_ok H) (λi. F) p'
     (asm_data_env p (assemble p ++ x)) (c * k) (sym_init s)`
    by (first_x_assum irule >> simp[sym_within_ok_gas]) >>
  `asm_data_env p (assemble p ++ x) = asm_data_env p' (assemble p' ++ x)`
    by (irule asm_data_env_agree >> simp[]) >>
  `sym_init (s with as_code := assemble p' ++ x) = sym_init s`
    by simp[sym_init_def] >>
  irule sym_within_asm_run_bounded >> simp[] >>
  qexists_tac `asm_data_env p' (assemble p' ++ x)` >>
  fs[asm_data_env_ok_asm_data_env]
QED

(* Relocate the concrete source's labels and keep its installed code when
   replaying the transported bound on the finalizer's output. *)
Theorem asm_refines_run_bounded_own:
  !p q.
    asm_static_wf p ∧ asm_static_wf q ∧
    (∃c. ∀P Q env own s k.
       sym_within_ok P Q ∧
       sym_run_within_for (sym_step_own p env own) P Q p k (sym_init s) ⇒
       sym_run_within_for (sym_step_own q env own) P Q q (c * k) (sym_init s)) ⇒
    ∃c. ∀H k s env lo lo'.
      s.as_pc = 0 ∧ code_labels_agree p lo ∧ code_labels_agree q lo' ∧
      asm_data_env_lo_ok lo p env s.as_code ∧
      asm_data_env_lo_ok lo' q env s.as_code ∧
      label_disciplined_own env s.as_code p s ∧
      asm_run_bounded lo (build_offset_to_pc p) p H k s ⇒
      asm_run_bounded lo' (build_offset_to_pc q) q H (c * k) s
Proof
  rpt gen_tac >> strip_tac >> qexists_tac `c` >> rpt gen_tac >> strip_tac >>
  `asm_sym_rel_own lo p env s.as_code s (sym_init s) /\
   asm_sym_rel_own lo' q env s.as_code s (sym_init s)` by
    metis_tac[asm_sym_rel_own_init] >>
  `sym_run_within_for (sym_step_own p env s.as_code) (sym_gas_ok H)
    (λi. F) p k (sym_init s)` by
    (mp_tac (Q.INST [`allow_own` |-> `T`, `own` |-> `s.as_code`]
       asm_run_bounded_sym_within_mode) >>
     disch_then (qspecl_then [`k`, `s`, `sym_init s`] mp_tac) >>
     fs[label_disciplined_own_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  qpat_x_assum `∀P Q env own s k. _`
    (qspecl_then [`sym_gas_ok H`, `λi. F`,
      `env`, `s.as_code`, `s`, `k`] mp_tac) >>
  simp[sym_within_ok_gas] >> strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `T`, `own` |-> `s.as_code`,
    `p` |-> `q`, `lo` |-> `lo'`] sym_within_asm_run_bounded_mode) >>
  disch_then (qspecl_then [`c * k`, `s`, `sym_init s`] mp_tac) >> simp[] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED
