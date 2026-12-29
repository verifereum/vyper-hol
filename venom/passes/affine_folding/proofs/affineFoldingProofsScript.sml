(*
 * Affine Folding Pass — Correctness Proof
 *
 * The original theorem statement (no preconditions) is FALSE.
 * Counterexample: non-SSA function with same variable defined in two blocks
 * causes DFG/lattice mismatch, producing incorrect rewrites.
 *
 * The weakened statement adds an SSA uniqueness precondition, which is
 * trivially satisfied by the Vyper pipeline (produces SSA IR).
 *)
Theory affineFoldingProofs
Ancestors
  venomFnInstsProofs instIdxIndep affineFoldingDefs execEquivProps passSimulationDefs passSimulationProps
  passSharedDefs passSharedProps stateEquivProps venomExecProps
  venomExecSemantics venomInst venomInstProps venomState
  dfgAnalysisProps passTransform passSharedList list indexedLists venomWf mmWfProofs[qualified,ignore_grammar]
Libs
  BasicProvers

(* ===== Framework: function equality from block equality with invariant ===== *)

(* If an invariant P holds on the initial state and is preserved by
   each block, and each block transforms identically when P holds,
   then run_function on the transformed function is identical. *)
Theorem run_blocks_map_inv_eq:
  !P bt fn fuel ctx s.
    (!bb. (bt bb).bb_label = bb.bb_label) /\
    (!bb fuel ctx s. MEM bb fn.fn_blocks /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ P s ==>
      run_block fuel ctx (bt bb) s = run_block fuel ctx bb s) /\
    (!bb fuel ctx s s'. MEM bb fn.fn_blocks /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ P s /\
      run_block fuel ctx bb s = OK s' ==> P s') /\
    P s ==>
    run_blocks fuel ctx (function_map_transform bt fn) s =
    run_blocks fuel ctx fn s
Proof
  ntac 3 gen_tac >> Induct_on `fuel` >> rpt gen_tac >> strip_tac
  >- simp[run_blocks_def] >>
  simp[Once run_blocks_unfold, SimpLHS, function_map_transform_def,
       lookup_block_map] >>
  simp[Once run_blocks_unfold, SimpRHS] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `run_block fuel ctx (bt bb) s = run_block fuel ctx bb s`
    by metis_tac[] >>
  pop_assum (fn th => REWRITE_TAC[th]) >>
  Cases_on `run_block fuel ctx bb s` >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  `P v` by metis_tac[] >>
  simp[GSYM function_map_transform_def] >>
  first_x_assum irule >> metis_tac[]
QED

(* run_function_map_inv_eq removed — callers use run_blocks_map_inv_eq directly *)

(* ===== Lattice Soundness Definitions ===== *)

Definition vi_sound_def:
  vi_sound (VarInfo base offset) v s =
    case FLOOKUP s.vs_vars v of
      NONE => T
    | SOME val =>
        case base of
          NONE => (val = offset)
        | SOME bop =>
            ?bval. eval_operand bop s = SOME bval /\ (val = bval + offset)
End

Definition vi_alist_sound_def:
  vi_alist_sound info s =
    !v vi. ALOOKUP info v = SOME vi ==> vi_sound vi v s
End

(* The lattice entry for out_var equals the transfer function result.
   This is guaranteed by SSA (no shadowing in ALOOKUP). *)
Definition vi_entry_consistent_def:
  vi_entry_consistent vi inst =
    case inst.inst_outputs of
      [] => T
    | [out_var] =>
        (case ALOOKUP vi out_var of
           NONE => T
         | SOME entry =>
             let out_op = Var out_var in
             if inst.inst_opcode = ADD then
               (case inst.inst_operands of
                  [] => T
                | [op1] => T
                | [op1; op2] =>
                    entry = transfer_add (vi_lookup vi op1)
                                         (vi_lookup vi op2) out_op
                | op1::op2::op3::rest => T)
             else if inst.inst_opcode = SUB then
               (case inst.inst_operands of
                  [] => T
                | [op1] => T
                | [op1; op2] =>
                    entry = transfer_sub (vi_lookup vi op1)
                                         (vi_lookup vi op2) out_op
                | op1::op2::op3::rest => T)
             else if inst.inst_opcode = ASSIGN then
               (case inst.inst_operands of
                  [] => T
                | [src] =>
                    entry = transfer_assign (vi_lookup vi src)
                | src1::src2::rest => T)
             else entry = VarInfo (SOME out_op) 0w)
    | out1::out2::out_rest => T
End

(* ===== Transform Shape Preservation ===== *)

Triviality af_positions_sorted:
  !bbs start. SORTED ($< LEX $<)
    (FLAT (MAPi (\b bb. MAPi (\i ins. (start + b,i)) bb.bb_instructions) bbs))
Proof
  Induct >> simp[combinTheory.o_DEF, arithmeticTheory.ADD_CLAUSES,
    GSYM arithmeticTheory.ADD_SUC, sortingTheory.SORTED_APPEND] >>
  rpt gen_tac >> rpt conj_tac
  >- simp[sortingTheory.SORTED_EL_LESS, pairTheory.LEX_DEF_THM]
  >- (first_x_assum (qspec_then `SUC start` mp_tac) >>
      simp[arithmeticTheory.ADD_CLAUSES] >>
      disch_then (ACCEPT_TAC o ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM])) >>
  simp[MEM_MAPi, MEM_FLAT, PULL_EXISTS, pairTheory.LEX_DEF_THM] >>
  rpt strip_tac >> decide_tac
QED

Triviality af_positions_distinct:
  SORTED ($< LEX $<) (positions:(num # num) list) ==> ALL_DISTINCT positions
Proof
  strip_tac >> irule sortingTheory.SORTED_ALL_DISTINCT >> qexists_tac `$< LEX $<` >>
  simp[relationTheory.irreflexive_def, pairTheory.LEX_DEF, pairTheory.FORALL_PROD]
QED

Triviality af_fold_visits:
  !P fn visit.
    (!cur b i. visit cur (b,i) =
       cur with fn_blocks :=
         LUPDATE ((EL b cur.fn_blocks) with bb_instructions :=
           LUPDATE (af_transform_inst (dfg_build_function cur) (af_compute_fn_var_info fn)
                     (EL i (EL b cur.fn_blocks).bb_instructions))
             i (EL b cur.fn_blocks).bb_instructions) b cur.fn_blocks) /\
    (!cur b i. P cur /\
       b < LENGTH fn.fn_blocks /\ i < LENGTH (EL b fn.fn_blocks).bb_instructions /\
       (cur with fn_blocks := fn.fn_blocks) = fn /\
       MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks =
         MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) fn.fn_blocks /\
       EL i (EL b cur.fn_blocks).bb_instructions = EL i (EL b fn.fn_blocks).bb_instructions ==>
       P (visit cur (b,i))) ==>
    !positions cur.
      P cur /\ ALL_DISTINCT positions /\
      (cur with fn_blocks := fn.fn_blocks) = fn /\
      MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks =
        MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) fn.fn_blocks /\
      (!b i. MEM (b,i) positions ==>
         b < LENGTH fn.fn_blocks /\ i < LENGTH (EL b fn.fn_blocks).bb_instructions /\
         EL i (EL b cur.fn_blocks).bb_instructions = EL i (EL b fn.fn_blocks).bb_instructions) ==>
      P (FOLDL visit cur positions) /\
      ((FOLDL visit cur positions) with fn_blocks := fn.fn_blocks) = fn /\
      MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) (FOLDL visit cur positions).fn_blocks =
        MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) fn.fn_blocks /\
      !b i. b < LENGTH fn.fn_blocks /\ i < LENGTH (EL b fn.fn_blocks).bb_instructions /\
        ~MEM (b,i) positions ==>
        EL i (EL b (FOLDL visit cur positions).fn_blocks).bb_instructions =
        EL i (EL b cur.fn_blocks).bb_instructions
Proof
  rpt gen_tac >> strip_tac >> Induct >- simp[] >>
  Cases >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `ALL_DISTINCT (_::_)` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  rename1 `~MEM (b,i) positions` >>
  `b < LENGTH fn.fn_blocks /\ i < LENGTH (EL b fn.fn_blocks).bb_instructions /\
   EL i (EL b cur.fn_blocks).bb_instructions = EL i (EL b fn.fn_blocks).bb_instructions`
    by metis_tac[MEM] >>
  `!n. n < LENGTH fn.fn_blocks ==> n < LENGTH cur.fn_blocks` by
    fs[LIST_EQ_REWRITE] >>
  qabbrev_tac `next = visit cur (b,i)` >>
  `P next` by metis_tac[Abbr `next`] >>
  `(next with fn_blocks := fn.fn_blocks) = fn` by simp[Abbr `next`] >>
  `MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) next.fn_blocks =
   MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) fn.fn_blocks` by
    (qpat_x_assum `MAP _ cur.fn_blocks = _` (SUBST1_TAC o SYM) >>
     simp[Abbr `next`, LUPDATE_MAP] >>
     irule LIST_EQ >> rw[EL_LUPDATE, EL_MAP]) >>
  `!c k. c < LENGTH fn.fn_blocks /\ (c,k) <> (b,i) ==>
     EL k (EL c next.fn_blocks).bb_instructions = EL k (EL c cur.fn_blocks).bb_instructions` by
    (rw[Abbr `next`, EL_LUPDATE] >> rw[EL_LUPDATE]) >>
  qpat_x_assum `!cur. _ ==> P (FOLDL _ cur _ ) /\ _` (qspec_then `next` mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[MEM]) >>
  strip_tac >> PURE_REWRITE_TAC [FOLDL] >>
  qpat_x_assum `Abbrev (next = _)`
    (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[] >> metis_tac[MEM]
QED

Theorem af_transform_function_preserves:
  !P fn.
    P fn /\
    (!cur b i.
       P cur /\
       b < LENGTH fn.fn_blocks /\ i < LENGTH (EL b fn.fn_blocks).bb_instructions /\
       (cur with fn_blocks := fn.fn_blocks) = fn /\
       MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks =
         MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) fn.fn_blocks /\
       EL i (EL b cur.fn_blocks).bb_instructions = EL i (EL b fn.fn_blocks).bb_instructions ==>
       P (cur with fn_blocks :=
          LUPDATE ((EL b cur.fn_blocks) with bb_instructions :=
            LUPDATE (af_transform_inst (dfg_build_function cur) (af_compute_fn_var_info fn)
                       (EL i (EL b fn.fn_blocks).bb_instructions))
              i (EL b cur.fn_blocks).bb_instructions) b cur.fn_blocks)) ==>
    P (af_transform_function fn)
Proof
  rpt gen_tac >> strip_tac >> simp[af_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL visit fn positions` >>
  `ALL_DISTINCT positions` by
    (irule af_positions_distinct >>
     mp_tac (Q.SPECL [`fn.fn_blocks`, `0`] af_positions_sorted) >> simp[Abbr `positions`]) >>
  mp_tac (Q.SPECL [`P`, `fn`, `visit`] af_fold_visits) >>
  impl_tac >- (simp[Abbr `visit`] >> metis_tac[]) >>
  disch_then (qspecl_then [`positions`, `fn`] mp_tac) >>
  fs[Abbr `positions`, MEM_FLAT, MEM_MAPi, PULL_EXISTS]
QED

Theorem af_transform_function_labels:
  !fn. MAP (\bb. bb.bb_label) (af_transform_function fn).fn_blocks =
       MAP (\bb. bb.bb_label) fn.fn_blocks
Proof
  gen_tac >>
  irule (BETA_RULE (Q.SPEC
    `\cur. MAP (\bb. bb.bb_label) cur.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks`
    af_transform_function_preserves)) >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `MAP (\bb. bb.bb_label) cur.fn_blocks = _` (SUBST1_TAC o SYM) >>
  simp[LUPDATE_MAP, LIST_EQ_REWRITE, EL_LUPDATE, EL_MAP] >>
  rw[]
QED

Theorem af_transform_position:
  !fn.
    ((af_transform_function fn) with fn_blocks := fn.fn_blocks) = fn /\
    MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) (af_transform_function fn).fn_blocks =
      MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) fn.fn_blocks /\
    !b i.
      b < LENGTH fn.fn_blocks /\ i < LENGTH (EL b fn.fn_blocks).bb_instructions ==>
      ?cur.
        (cur with fn_blocks := fn.fn_blocks) = fn /\
        MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks =
          MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) fn.fn_blocks /\
        (!c k. c < LENGTH fn.fn_blocks /\ k < LENGTH (EL c fn.fn_blocks).bb_instructions ==>
           EL k (EL c cur.fn_blocks).bb_instructions =
             if c < b \/ c = b /\ k < i
             then EL k (EL c (af_transform_function fn).fn_blocks).bb_instructions
             else EL k (EL c fn.fn_blocks).bb_instructions) /\
        (!v. 1 < LENGTH (dfg_get_uses (dfg_build_function fn) v) ==>
             1 < LENGTH (dfg_get_uses (dfg_build_function cur) v)) /\
        EL i (EL b (af_transform_function fn).fn_blocks).bb_instructions =
          af_transform_inst (dfg_build_function cur) (af_compute_fn_var_info fn)
            (EL i (EL b fn.fn_blocks).bb_instructions)
Proof
  gen_tac >> simp[af_transform_function_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `FOLDL visit fn positions` >>
  `SORTED ($< LEX $<) positions` by
    (simp[Abbr `positions`] >> mp_tac (Q.SPECL [`fn.fn_blocks`, `0`] af_positions_sorted) >> simp[]) >>
  `ALL_DISTINCT positions` by simp[af_positions_distinct] >>
  `!b i. MEM (b,i) positions <=>
          b < LENGTH fn.fn_blocks /\ i < LENGTH (EL b fn.fn_blocks).bb_instructions` by
    simp[Abbr `positions`, MEM_FLAT, MEM_MAPi, PULL_EXISTS] >>
  qabbrev_tac `shape = \gn. MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) gn.fn_blocks` >>
  qabbrev_tac `shared = \gn. !v. 1 < LENGTH (dfg_get_uses (dfg_build_function fn) v) ==>
    1 < LENGTH (dfg_get_uses (dfg_build_function gn) v)` >>
  `shared fn` by simp[Abbr `shared`] >>
  `!dfg info ins v. 1 < LENGTH (dfg_get_uses dfg v) /\ MEM (Var v) ins.inst_operands ==>
     af_transform_inst dfg info ins = ins` by
    (POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     `!base. af_effective_base dfg {} (Var v) base = Var v` by
       (gen_tac >> simp[Once af_effective_base_def] >> IF_CASES_TAC >> fs[]) >>
     qabbrev_tac `ext = if ins.inst_opcode = ADD then af_extract_val_lit ins
                        else af_extract_sub_val_lit ins` >>
     `ext = NONE \/ ?l. ext = SOME (Var v,l)` by
       (Cases_on `ins.inst_operands` >> fs[] >>
        rename1 `ins.inst_operands = a::rest` >> Cases_on `rest`
        >- fs[Abbr `ext`, af_extract_val_lit_def, af_extract_sub_val_lit_def] >>
        fs[] >> rename1 `ins.inst_operands = a::b::rest` >> Cases_on `rest` >>
        fs[Abbr `ext`, af_extract_val_lit_def, af_extract_sub_val_lit_def] >>
        rpt strip_tac >> gvs[passSharedDefsTheory.is_lit_op_def, AllCaseEqs()] >>
        Cases_on `ins.inst_opcode = ADD` >> fs[] >> metis_tac[]) >>
     `af_rewrite_inst dfg info ins = NONE` suffices_by simp[af_transform_inst_def] >>
     qpat_x_assum `Abbrev (ext = _)` (fn th =>
       PURE_REWRITE_TAC [af_rewrite_inst_def, LET_THM,
         GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     BasicProvers.EVERY_CASE_TAC >> fs[]) >>
  `!gn b i. shared gn /\ b < LENGTH gn.fn_blocks /\
    i < LENGTH (EL b gn.fn_blocks).bb_instructions ==> shared (visit gn (b,i))` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     simp[Abbr `shared`] >> rpt strip_tac >>
     qabbrev_tac `next = visit gn (b,i)` >>
     `1 < LENGTH (dfg_get_uses (dfg_build_function gn) v)` by (fs[] >> metis_tac[]) >>
     `set (dfg_get_uses (dfg_build_function gn) v) SUBSET
      set (dfg_get_uses (dfg_build_function next) v)` by
       (simp[pred_setTheory.SUBSET_DEF] >> rpt strip_tac >>
        drule dfg_build_function_uses_sound >> strip_tac >>
        irule dfg_build_function_uses_complete >> simp[] >>
        `?c k. c < LENGTH gn.fn_blocks /\
           k < LENGTH (EL c gn.fn_blocks).bb_instructions /\
           x = EL k (EL c gn.fn_blocks).bb_instructions` by
          metis_tac[fn_insts_mem_block, MEM_EL] >>
        `EL k (EL c next.fn_blocks).bb_instructions = x` by
          (Cases_on `c = b` >> Cases_on `k = i` >>
           fs[Abbr `next`, Abbr `visit`, EL_LUPDATE] >>
           metis_tac[MEM_operand_vars_eq_Var]) >>
        `c < LENGTH next.fn_blocks /\ k < LENGTH (EL c next.fn_blocks).bb_instructions` by
          (Cases_on `c = b` >> fs[Abbr `next`, Abbr `visit`, EL_LUPDATE]) >>
        metis_tac[MEM_fn_insts, EL_MEM]) >>
     `CARD (set (dfg_get_uses (dfg_build_function gn) v)) <=
      CARD (set (dfg_get_uses (dfg_build_function next) v))` by
        metis_tac[pred_setTheory.CARD_SUBSET, FINITE_LIST_TO_SET] >>
     fs[ALL_DISTINCT_CARD_LIST_TO_SET, dfg_build_function_uses_distinct]) >>
  `!ps gn. shared gn /\ ALL_DISTINCT ps /\ (gn with fn_blocks := fn.fn_blocks) = fn /\ shape gn = shape fn /\
    (!b i. MEM (b,i) ps ==> MEM (b,i) positions /\
       EL i (EL b gn.fn_blocks).bb_instructions = EL i (EL b fn.fn_blocks).bb_instructions) ==>
    shared (FOLDL visit gn ps) /\
    ((FOLDL visit gn ps) with fn_blocks := fn.fn_blocks) = fn /\
    shape (FOLDL visit gn ps) = shape fn /\
    !b i. MEM (b,i) positions /\ ~MEM (b,i) ps ==>
       EL i (EL b (FOLDL visit gn ps).fn_blocks).bb_instructions = EL i (EL b gn.fn_blocks).bb_instructions` by
    (mp_tac (Q.SPECL [`shared`, `fn`, `visit`] af_fold_visits) >>
     impl_tac
     >- (conj_tac >- simp[Abbr `visit`] >>
         rpt strip_tac >>
         `b < LENGTH cur.fn_blocks /\
          i < LENGTH (EL b cur.fn_blocks).bb_instructions` by
           (fs[MAP_EQ_LIST_REL, LIST_REL_EL_EQN] >> metis_tac[]) >>
         metis_tac[]) >>
     strip_tac >> simp[Abbr `shape`] >> qx_genl_tac [`ps`, `gn`] >> strip_tac >>
     first_x_assum (qspecl_then [`ps`, `gn`] mp_tac) >> simp[] >> metis_tac[]) >>
  `((FOLDL visit fn positions) with fn_blocks := fn.fn_blocks) = fn /\
   shape (FOLDL visit fn positions) = shape fn` by
    (qpat_assum `!ps gn. _ ==> _` (qspecl_then [`positions`, `fn`] mp_tac) >> simp[]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `MEM (b,i) positions` by simp[] >>
  qpat_assum `MEM (b,i) positions`
    (qx_choosel_then [`pre`, `post`] assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
  `ALL_DISTINCT pre /\ ALL_DISTINCT post` by fs[ALL_DISTINCT_APPEND] >>
  `(!c k. MEM (c,k) pre ==> c < b \/ c = b /\ k < i) /\
   (!c k. MEM (c,k) post ==> b < c \/ c = b /\ i < k)` by
    (qpat_x_assum `SORTED _ positions` mp_tac >>
     simp[sortingTheory.SORTED_APPEND, sortingTheory.SORTED_EQ, pairTheory.LEX_DEF_THM] >>
     strip_tac >> conj_tac >> rpt gen_tac >> strip_tac
     >- (qpat_x_assum `!x y. MEM x pre ==> _`
          (qspecl_then [`(c,k)`, `(b,i)`] mp_tac) >>
         asm_rewrite_tac [pairTheory.LEX_DEF_THM]) >>
     qpat_x_assum `!y. MEM y post ==> _` (qspec_then `(c,k)` mp_tac) >>
     asm_rewrite_tac [pairTheory.LEX_DEF_THM] >> decide_tac) >>
  qabbrev_tac `cur = FOLDL visit fn pre` >>
  `shared cur /\ ((cur with fn_blocks := fn.fn_blocks) = fn) /\ shape cur = shape fn /\
   (!c k. MEM (c,k) positions /\ ~MEM (c,k) pre ==>
     EL k (EL c cur.fn_blocks).bb_instructions = EL k (EL c fn.fn_blocks).bb_instructions)` by
    (simp_tac (srw_ss()) [Abbr `cur`] >>
     qpat_assum `!ps gn. _ ==> _` (qspecl_then [`pre`, `fn`] mp_tac) >>
     simp[MEM_APPEND] >> metis_tac[MEM_APPEND, MEM]) >>
  `!c k. c < LENGTH fn.fn_blocks /\ k < LENGTH (EL c fn.fn_blocks).bb_instructions /\
          ~(c < b \/ c = b /\ k < i) ==>
     EL k (EL c cur.fn_blocks).bb_instructions = EL k (EL c fn.fn_blocks).bb_instructions` by
    metis_tac[] >>
  qabbrev_tac `next = visit cur (b,i)` >>
  `EL i (EL b cur.fn_blocks).bb_instructions = EL i (EL b fn.fn_blocks).bb_instructions` by
    (qpat_assum `!c k. _ /\ _ /\ ~(_ \/ _) ==> _`
       (qspecl_then [`b`, `i`] mp_tac) >> simp[]) >>
  `shared next /\ ((next with fn_blocks := fn.fn_blocks) = fn) /\ shape next = shape fn` by
    (qpat_assum `!ps gn. _ ==> _` (qspecl_then [`[(b,i)]`, `cur`] mp_tac) >>
     impl_tac >- simp[] >> strip_tac >> fs[Abbr `next`]) >>
  `!n. n < LENGTH fn.fn_blocks ==> n < LENGTH cur.fn_blocks /\
        LENGTH (EL n cur.fn_blocks).bb_instructions = LENGTH (EL n fn.fn_blocks).bb_instructions` by
    (qx_gen_tac `n` >> strip_tac >> fs[Abbr `shape`] >>
     qpat_x_assum `MAP _ cur.fn_blocks = _`
       (mp_tac o Q.AP_TERM `\xs. (LENGTH xs, SND (EL n xs))`) >>
     simp[] >> strip_tac >>
     `n < LENGTH cur.fn_blocks` by metis_tac[] >>
     qpat_x_assum `SND _ = SND _` mp_tac >> simp[EL_MAP]) >>
  `!c k. c < LENGTH fn.fn_blocks /\ k < LENGTH (EL c fn.fn_blocks).bb_instructions /\
         (c,k) <> (b,i) ==>
     EL k (EL c next.fn_blocks).bb_instructions = EL k (EL c cur.fn_blocks).bb_instructions` by
    (rw[Abbr `next`, Abbr `visit`, EL_LUPDATE] >> rw[EL_LUPDATE]) >>
  `FOLDL visit fn positions = FOLDL visit next post` by
    (qpat_x_assum `positions = _` SUBST1_TAC >>
     simp[rich_listTheory.FOLDL_APPEND, Abbr `next`, Abbr `cur`]) >>
  `!c k. MEM (c,k) positions /\ ~MEM (c,k) post ==>
     EL k (EL c (FOLDL visit fn positions).fn_blocks).bb_instructions =
     EL k (EL c next.fn_blocks).bb_instructions` by
    (qpat_assum `!ps gn. _ ==> _` (qspecl_then [`post`, `next`] mp_tac) >>
     impl_tac >- (simp[] >> qx_genl_tac [`c`, `k`] >> strip_tac >>
        `MEM (c,k) positions` by
          (qpat_assum `positions = _` (fn th => PURE_REWRITE_TAC [th, MEM_APPEND, MEM]) >> simp[]) >>
        `b < c \/ b = c /\ i < k` by metis_tac[] >>
        `~(c < b \/ c = b /\ k < i) /\ (c,k) <> (b,i)` by (simp[] >> decide_tac) >>
        metis_tac[]) >>
     metis_tac[]) >>
  qexists_tac `cur` >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `c < b \/ c = b /\ k < i` >> simp[] >>
      `~MEM (c,k) post /\ (c,k) <> (b,i)` by
        (conj_tac
         >- (disch_tac >> qpat_x_assum `!c k. MEM (c,k) post ==> _`
               (qspecl_then [`c`, `k`] mp_tac) >> asm_rewrite_tac [] >> decide_tac) >>
         simp[] >> decide_tac) >>
      metis_tac[]) >>
  `~MEM (b,i) post` by fs[ALL_DISTINCT_APPEND] >>
  `EL i (EL b (FOLDL visit fn positions).fn_blocks).bb_instructions =
   EL i (EL b next.fn_blocks).bb_instructions` by metis_tac[] >>
  `b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions` by metis_tac[] >>
  qpat_x_assum `FOLDL visit fn positions = FOLDL visit next post` (SUBST1_TAC o SYM) >>
  qpat_x_assum `EL i (EL b (FOLDL visit fn positions).fn_blocks).bb_instructions = _` SUBST1_TAC >>
  simp[Abbr `next`, Abbr `visit`, EL_LUPDATE]
QED

(* ===== Opcode-specific step_inst_base lemmas ===== *)

Theorem step_inst_base_ADD:
  !inst s. inst.inst_opcode = ADD ==>
    step_inst_base inst s = exec_pure2 word_add inst s
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC[step_inst_base_def] >> simp[]
QED

Theorem step_inst_base_SUB:
  !inst s. inst.inst_opcode = SUB ==>
    step_inst_base inst s = exec_pure2 word_sub inst s
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC[step_inst_base_def] >> simp[]
QED

Theorem step_inst_base_ASSIGN:
  !inst s. inst.inst_opcode = ASSIGN ==>
    step_inst_base inst s =
      case (inst.inst_operands, inst.inst_outputs) of
        ([op1], [out]) =>
          (case eval_operand op1 s of
            SOME v => OK (update_var out v s)
          | NONE => Error "undefined operand")
      | _ => Error "assign requires 1 operand and single output"
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC[step_inst_base_def] >> simp[]
QED

(* Helper: when af_rewrite_inst succeeds, extract all structural info *)
Theorem af_rewrite_inst_cases:
  !dfg vi inst result.
    af_rewrite_inst dfg vi inst = SOME result ==>
    ?out_var vi_b offset op1 op2.
      (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
      inst.inst_outputs = [out_var] /\
      inst.inst_operands = [op1; op2] /\
      result.inst_outputs = [out_var] /\
      ALOOKUP vi out_var = SOME (VarInfo (SOME vi_b) offset) /\
      vi_b <> Var out_var /\
      ((result.inst_opcode = ASSIGN /\
        ?eff_base. result.inst_operands = [eff_base]) \/
       (result.inst_opcode = ADD /\
        ?eff_offset eff_base. result.inst_operands = [Lit eff_offset; eff_base]))
Proof
  rpt strip_tac >>
  gvs[af_rewrite_inst_def, vi_base_def, vi_offset_def,
      af_extract_val_lit_def, af_extract_sub_val_lit_def,
      AllCaseEqs()] >>
  Cases_on `vi'` >> gvs[vi_base_def, vi_offset_def]
QED

(* Word arithmetic helpers for affine folding *)
Theorem word_sub_0_eq[local]:
  !(a:'a word) b. a - b = 0w ==> b = a
Proof
  rpt strip_tac >>
  sg `a = a - b + b` >- rewrite_tac[wordsTheory.WORD_SUB_ADD] >>
  gvs[wordsTheory.WORD_ADD_0]
QED

Theorem word_sub_add_rearrange[local]:
  !(a:'a word) b c. a - b + (c + b) = c + a
Proof
  metis_tac[wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_ADD_COMM,
            wordsTheory.WORD_SUB_ADD]
QED

(* Key lemma: the rewrite result evaluates to the same value as
   eval(vi_b) + offset, for both ASSIGN and ADD result forms.

   This is the semantic core of af_rewrite_inst correctness.
   Uses AllCaseEqs to decompose the definition, then handles
   direct (eff_base = vi_b) and indirect (eff_base = Var ev) subcases. *)
Theorem af_rewrite_inst_result_sound:
  !dfg vi inst result s out_var vi_b offset.
    af_rewrite_inst dfg vi inst = SOME result /\
    (!v entry. MEM (Var v) result.inst_operands /\ ALOOKUP vi v = SOME entry ==>
       vi_sound entry v s) /\
    inst.inst_outputs = [out_var] /\
    ALOOKUP vi out_var = SOME (VarInfo (SOME vi_b) offset) /\
    (!v. MEM (Var v) result.inst_operands ==>
         eval_operand (Var v) s <> NONE) ==>
    ?bval.
      eval_operand vi_b s = SOME bval /\
      ((result.inst_opcode = ASSIGN /\
        ?eff_base. result.inst_operands = [eff_base] /\
          eval_operand eff_base s = SOME (bval + offset)) \/
       (result.inst_opcode = ADD /\
        ?eff_offset eff_base ebval. result.inst_operands = [Lit eff_offset; eff_base] /\
          eval_operand eff_base s = SOME ebval /\
          eff_offset + ebval = bval + offset))
Proof
  rpt gen_tac >> strip_tac >>
  gvs[af_rewrite_inst_def, vi_base_def, vi_offset_def,
      af_extract_val_lit_def, af_extract_sub_val_lit_def,
      AllCaseEqs()] >>
  gvs[eval_operand_def, lookup_var_def, wordsTheory.WORD_ADD_0] >>
  (* Convert FLOOKUP ≠ NONE to FLOOKUP = SOME y *)
  imp_res_tac (prove(``!x:'a option. x <> NONE ==> ?y. x = SOME y``,
                     Cases >> simp[])) >>
  gvs[] >>
  res_tac >>
  TRY (Cases_on `evi`) >>
  gvs[eval_operand_def, lookup_var_def, vi_sound_def,
      vi_base_def, vi_offset_def] >>
  (* Word arithmetic: commutativity, sub-to-eq, rearrange *)
  TRY (imp_res_tac word_sub_0_eq >> gvs[] >> NO_TAC) >>
  metis_tac[word_sub_add_rearrange, wordsTheory.WORD_ADD_COMM]
QED

(* af_effective_base on a Label returns it unchanged *)
Theorem af_effective_base_label[local]:
  !dfg visited l target.
    af_effective_base dfg visited (Label l) target =
    if Label l = target then target else Label l
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC[af_effective_base_def] >> simp[]
QED

(* Project only the input shape and lattice lookup, not the result's
   opcode/operand alternatives or any arithmetic conditions. *)
Theorem af_rewrite_inst_operand_projection[local]:
  !dfg vi inst result.
    af_rewrite_inst dfg vi inst = SOME result ==>
    ?out_var vi_b offset op1 op2.
      inst.inst_outputs = [out_var] /\
      inst.inst_operands = [op1; op2] /\
      ALOOKUP vi out_var = SOME (VarInfo (SOME vi_b) offset)
Proof
  rpt strip_tac >> drule af_rewrite_inst_cases >> strip_tac >>
  qexistsl_tac [`out_var`, `vi_b`, `offset`, `op1`, `op2`] >> simp[]
QED

(* Keep the arithmetic payload opaque: a Label immediate base cannot move,
   so the rewrite exits before computing any effective offset. *)
val af_label_fixed = prove (
  ``!dfg visited l target.
      af_effective_base dfg visited (Label l) target = Label l``,
  rpt gen_tac >> rw[af_effective_base_label]);

val af_label_branch_ss = bool_ss ++ rewrites
  [LET_THM, vi_base_def, af_rewrite_inst_def,
   af_extract_val_lit_def, af_extract_sub_val_lit_def, is_lit_op_def,
   af_label_fixed, operand_case_def, operand_distinct,
   optionTheory.option_case_def, optionTheory.option_CLAUSES,
   pairTheory.pair_case_thm, listTheory.list_case_def];

(* af_rewrite_inst only succeeds for non-Label operands *)
Theorem af_rewrite_inst_no_labels:
  !dfg vi inst result.
    af_rewrite_inst dfg vi inst = SOME result ==>
    !l. ~MEM (Label l) inst.inst_operands
Proof
  rpt strip_tac >>
  drule af_rewrite_inst_operand_projection >> strip_tac >>
  gvs[listTheory.MEM] >>
  FIRST [rename1 `inst.inst_operands = [Label l; op]`,
         rename1 `inst.inst_operands = [op; Label l]`] >>
  Cases_on `op` >>
  full_simp_tac af_label_branch_ss [] >>
  Cases_on `vi_b` >> full_simp_tac af_label_branch_ss [] >>
  Cases_on `inst.inst_opcode = ADD` >>
  full_simp_tac af_label_branch_ss []
QED

(* Helper: non-label operands evaluate when Var operands are defined *)
Theorem eval_operand_non_label:
  !op st.
    (!v. op = Var v ==> eval_operand (Var v) st <> NONE) /\
    (!l. op <> Label l) ==>
    ?val. eval_operand op st = SOME val
Proof
  Cases >> simp[eval_operand_def, lookup_var_def] >>
  rpt strip_tac >> res_tac >> gvs[eval_operand_def, lookup_var_def] >>
  Cases_on `FLOOKUP st.vs_vars s` >> gvs[]
QED

(* ===== Block-Level Equality ===== *)

Theorem get_instruction_map:
  !bb f idx.
    get_instruction (bb with bb_instructions := MAP f bb.bb_instructions) idx =
    OPTION_MAP f (get_instruction bb idx)
Proof
  rw[get_instruction_def] >> rw[listTheory.EL_MAP]
QED

Theorem exec_block_inst_transform_eq:
  !P ft bb fuel ctx s.
    P s /\
    (!inst. MEM inst bb.bb_instructions ==>
       is_terminator (ft inst).inst_opcode = is_terminator inst.inst_opcode) /\
    (!inst s'. P s' /\ MEM inst bb.bb_instructions /\
       get_instruction bb s'.vs_inst_idx = SOME inst ==>
       step_inst fuel ctx (ft inst) s' = step_inst fuel ctx inst s') /\
    (!inst s' s''.
       MEM inst bb.bb_instructions /\ P s' /\
       get_instruction bb s'.vs_inst_idx = SOME inst /\
       ~is_terminator inst.inst_opcode /\
       step_inst fuel ctx inst s' = OK s'' ==>
       P (s'' with vs_inst_idx := SUC s'.vs_inst_idx)) ==>
    exec_block fuel ctx (bb with bb_instructions :=
      MAP ft bb.bb_instructions) s =
    exec_block fuel ctx bb s
Proof
  rpt gen_tac >> strip_tac >>
  Induct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  simp[Once exec_block_def, SimpLHS, get_instruction_map] >>
  simp[Once exec_block_def, SimpRHS] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `SOME inst` >>
  `MEM inst bb.bb_instructions`
    by (fs[get_instruction_def, listTheory.MEM_EL] >> metis_tac[]) >>
  `step_inst fuel ctx (ft inst) s = step_inst fuel ctx inst s`
    by metis_tac[] >>
  simp[] >>
  Cases_on `step_inst fuel ctx inst s` >> simp[] >>
  `is_terminator (ft inst).inst_opcode = is_terminator inst.inst_opcode`
    by metis_tac[] >>
  simp[] >>
  IF_CASES_TAC >> simp[]
  (* Non-terminator, OK — recurse *)
  >- ((* Base case: 0 = LENGTH - idx contradicts get_instruction = SOME *)
      gvs[get_instruction_def]) >>
  (* Step case: apply IH *)
  first_x_assum (qspecl_then [`bb`, `v' with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
  simp[] >>
  (impl_tac >- (gvs[get_instruction_def] >> metis_tac[])) >>
  disch_then irule >> metis_tac[]
QED

(* Affine transform preserves is_terminator: ADD/SUB are not terminators,
   and the transform only changes ADD/SUB to ASSIGN/ADD (also not terminators).
   For other opcodes, the transform is the identity. *)
Theorem af_transform_inst_terminator:
  !dfg vi inst.
    is_terminator (af_transform_inst dfg vi inst).inst_opcode =
    is_terminator inst.inst_opcode
Proof
  rpt strip_tac >>
  rw[af_transform_inst_def] >>
  rpt (BasicProvers.PURE_CASE_TAC >> gvs[]) >>
  imp_res_tac af_rewrite_inst_cases >> gvs[] >> EVAL_TAC
QED

Theorem af_transform_inst_phi_identity[local]:
  !dfg vi inst.
    inst.inst_opcode = PHI ==>
    af_transform_inst dfg vi inst = inst
Proof
  rw[af_transform_inst_def]
QED

Theorem af_rewrite_inst_not_phi[local]:
  !dfg vi inst result.
    af_rewrite_inst dfg vi inst = SOME result ==>
    result.inst_opcode <> PHI
Proof
  rpt strip_tac >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[]
QED

Theorem af_transform_inst_not_phi:
  !dfg vi inst.
    inst.inst_opcode <> PHI ==>
    (af_transform_inst dfg vi inst).inst_opcode <> PHI
Proof
  rw[af_transform_inst_def] >>
  Cases_on `af_rewrite_inst dfg vi inst` >> gvs[] >>
  drule af_rewrite_inst_not_phi >> simp[]
QED

(* ===== Structural properties of af_rewrite_inst ===== *)

Theorem af_rewrite_inst_preserves_id[local]:
  !dfg vi inst result.
    af_rewrite_inst dfg vi inst = SOME result ==>
    result.inst_id = inst.inst_id
Proof
  rw[af_rewrite_inst_def] >>
  gvs[AllCaseEqs()]
QED

Theorem af_rewrite_inst_preserves_outputs[local]:
  !dfg vi inst result.
    af_rewrite_inst dfg vi inst = SOME result ==>
    result.inst_outputs = inst.inst_outputs
Proof
  rw[af_rewrite_inst_def] >>
  gvs[AllCaseEqs()]
QED

Theorem af_rewrite_inst_not_terminator[local]:
  !dfg vi inst result.
    af_rewrite_inst dfg vi inst = SOME result ==>
    ~is_terminator result.inst_opcode
Proof
  rw[af_rewrite_inst_def] >>
  gvs[AllCaseEqs(), is_terminator_def]
QED

(* ===== Per-instruction structural properties ===== *)

Theorem af_transform_inst_id:
  !dfg vi inst.
    (af_transform_inst dfg vi inst).inst_id = inst.inst_id
Proof
  rw[af_transform_inst_def] >>
  EVERY_CASE_TAC >> rw[] >>
  imp_res_tac af_rewrite_inst_preserves_id >> rw[]
QED

Theorem af_transform_inst_outputs:
  !dfg vi inst.
    (af_transform_inst dfg vi inst).inst_outputs = inst.inst_outputs
Proof
  rw[af_transform_inst_def] >>
  EVERY_CASE_TAC >> rw[] >>
  imp_res_tac af_rewrite_inst_preserves_outputs >> rw[]
QED

Theorem af_transform_inst_terminator_identity[local]:
  !dfg vi inst.
    is_terminator inst.inst_opcode ==>
    af_transform_inst dfg vi inst = inst
Proof
  rw[af_transform_inst_def] >>
  Cases_on `inst.inst_outputs = []` >> simp[] >>
  Cases_on `inst.inst_opcode` >> fs[is_terminator_def] >>
  simp[af_rewrite_inst_def]
QED

Theorem af_transform_inst_not_terminator[local]:
  !dfg vi inst.
    ~is_terminator inst.inst_opcode ==>
    ~is_terminator (af_transform_inst dfg vi inst).inst_opcode
Proof
  rw[af_transform_inst_def] >>
  EVERY_CASE_TAC >> rw[] >>
  imp_res_tac af_rewrite_inst_not_terminator >> rw[]
QED

Theorem af_transform_inst_phi[local]:
  !dfg vi inst.
    inst.inst_opcode = PHI ==>
    (af_transform_inst dfg vi inst).inst_opcode = PHI
Proof
  rw[af_transform_inst_def]
QED

(* ===== Obligations ===== *)

Theorem af_preserves_ssa_form:
  !fn. wf_function fn /\ ssa_form fn ==> ssa_form (af_transform_function fn)
Proof
  rpt strip_tac >>
  irule (Q.SPEC `ssa_form` af_transform_function_preserves) >>
  simp[] >> rpt strip_tac >>
  `b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions` by
    (qpat_x_assum `MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks = _`
       (mp_tac o Q.AP_TERM `\xs. (LENGTH xs, SND (EL b xs))`) >>
     simp[] >> strip_tac >>
     `b < LENGTH cur.fn_blocks` by metis_tac[] >>
     qpat_x_assum `SND _ = SND _` mp_tac >> simp[EL_MAP]) >>
  qpat_x_assum `EL i (EL b cur.fn_blocks).bb_instructions = _` (SUBST1_TAC o SYM) >>
  qabbrev_tac `dfg = dfg_build_function cur` >>
  qabbrev_tac `info = af_compute_fn_var_info fn` >>
  qabbrev_tac `bb = EL b cur.fn_blocks` >>
  qabbrev_tac `next = af_transform_inst dfg info (EL i bb.bb_instructions)` >>
  `MAP (\j. j.inst_outputs) (LUPDATE next i bb.bb_instructions) =
   MAP (\j. j.inst_outputs) bb.bb_instructions` by
    (simp[LUPDATE_MAP] >> irule LIST_EQ >>
     rw[EL_LUPDATE, EL_MAP, Abbr `next`, af_transform_inst_outputs]) >>
  fs[ssa_form_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
     rich_listTheory.MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  `MAP (\block. MAP (\j. j.inst_outputs) block.bb_instructions)
       (LUPDATE (bb with bb_instructions := LUPDATE next i bb.bb_instructions) b
          cur.fn_blocks) =
   MAP (\block. MAP (\j. j.inst_outputs) block.bb_instructions) cur.fn_blocks` by
    (simp[LUPDATE_MAP] >> irule LIST_EQ >>
     rw[EL_LUPDATE, EL_MAP] >> simp[Abbr `bb`]) >>
  simp[]
QED

Theorem af_visit_wf_function:
  wf_function cur /\
  b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions ==>
  wf_function (cur with fn_blocks :=
    LUPDATE ((EL b cur.fn_blocks) with bb_instructions :=
      LUPDATE (af_transform_inst dfg info (EL i (EL b cur.fn_blocks).bb_instructions))
        i (EL b cur.fn_blocks).bb_instructions) b cur.fn_blocks)
Proof
  strip_tac >>
  irule mmWfProofsTheory.indexed_replacement_wf >> simp[] >>
  qabbrev_tac `bb = EL b cur.fn_blocks` >>
  qabbrev_tac `rewrite_at = \n inst. if n = i then af_transform_inst dfg info inst else inst` >>
  `LUPDATE (af_transform_inst dfg info (EL i bb.bb_instructions)) i bb.bb_instructions =
   MAPi rewrite_at bb.bb_instructions` by
    (simp[LIST_EQ_REWRITE, EL_LUPDATE, Abbr `rewrite_at`] >> rw[]) >>
  simp[] >> rpt conj_tac
  >~ [`bb_well_formed _`]
  >- (irule mapi_transform_bb_well_formed >>
      `bb_well_formed bb` by (fs[wf_function_def, Abbr `bb`] >> metis_tac[EL_MEM]) >>
      rw[Abbr `rewrite_at`, af_transform_inst_terminator_identity, af_transform_inst_not_terminator,
         af_transform_inst_phi, af_transform_inst_not_phi])
  >~ [`bb_succs _ = bb_succs _`]
  >- (irule mapi_transform_bb_succs >>
      simp[Abbr `bb`] >>
      rw[Abbr `rewrite_at`, af_transform_inst_terminator_identity, af_transform_inst_not_terminator]) >>
  `MAP (\j. j.inst_id) (MAPi rewrite_at bb.bb_instructions) =
   MAP (\j. j.inst_id) bb.bb_instructions` by
    (rw[LIST_EQ_REWRITE, EL_MAP, Abbr `rewrite_at`] >>
     rw[af_transform_inst_id]) >>
  `MAP (\block. MAP (\j. j.inst_id) block.bb_instructions)
       (LUPDATE (bb with bb_instructions := MAPi rewrite_at bb.bb_instructions) b
          cur.fn_blocks) =
   MAP (\block. MAP (\j. j.inst_id) block.bb_instructions) cur.fn_blocks` by
    (simp[LUPDATE_MAP] >> irule LIST_EQ >>
     rw[EL_LUPDATE, EL_MAP] >> simp[Abbr `bb`]) >>
  fs[wf_function_def, fn_inst_ids_distinct_def]
QED

Theorem af_preserves_wf_function:
  !fn. wf_function fn ==> wf_function (af_transform_function fn)
Proof
  rpt strip_tac >>
  irule (Q.SPEC `wf_function` af_transform_function_preserves) >>
  simp[] >> rpt strip_tac >>
  `b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions` by
    (qpat_x_assum `MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks = _`
       (mp_tac o Q.AP_TERM `\xs. (LENGTH xs, SND (EL b xs))`) >>
     simp[] >> strip_tac >>
     `b < LENGTH cur.fn_blocks` by metis_tac[] >>
     qpat_x_assum `SND _ = SND _` mp_tac >> simp[EL_MAP]) >>
  qpat_x_assum `EL i (EL b cur.fn_blocks).bb_instructions = _` (SUBST1_TAC o SYM) >>
  match_mp_tac (Q.INST [`cur` |-> `cur`, `b` |-> `b`, `i` |-> `i`,
    `dfg` |-> `dfg_build_function cur`, `info` |-> `af_compute_fn_var_info fn`]
    af_visit_wf_function) >> simp[]
QED

Theorem eval_phis_af_transform_slots:
  !insts insts1.
    LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i) insts insts1 ==>
    !s. eval_phis s insts1 = eval_phis s insts
Proof
  Induct >> Cases_on `insts1` >> simp[] >> rpt strip_tac >> gvs[] >>
  rename1 `eval_phis s (af_transform_inst _ _ inst :: _)` >>
  Cases_on `inst.inst_opcode = PHI` >>
  simp[eval_phis_def, af_transform_inst_phi_identity, af_transform_inst_not_phi]
QED

Theorem phi_prefix_length_af_transform_slots:
  !insts insts1.
    LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i) insts insts1 ==>
    phi_prefix_length insts1 = phi_prefix_length insts
Proof
  Induct >> Cases_on `insts1` >> simp[] >> rpt strip_tac >> gvs[] >>
  rename1 `phi_prefix_length (af_transform_inst _ _ inst :: _)` >>
  Cases_on `inst.inst_opcode = PHI` >>
  simp[phi_prefix_length_def, af_transform_inst_phi_identity, af_transform_inst_not_phi]
QED

Triviality af_rewrite_chain_source:
  af_rewrite_inst dfg info inst = SOME x /\ MEM v x.inst_outputs /\
  (x.inst_opcode = ASSIGN /\ x.inst_operands = [a] \/
   x.inst_opcode = ADD /\ ~is_lit_op a /\
     (x.inst_operands = [a; Lit l] \/ x.inst_operands = [Lit l; a])) ==>
  ?src target w.
    a = af_effective_base dfg {} src target /\ MEM v inst.inst_outputs /\
    (inst.inst_opcode = ADD /\ ~is_lit_op src /\
       (inst.inst_operands = [src; Lit w] \/ inst.inst_operands = [Lit w; src]) \/
     inst.inst_opcode = SUB /\ ~is_lit_op src /\ inst.inst_operands = [src; Lit w])
Proof
  simp[af_rewrite_inst_def, LET_THM, AllCaseEqs()] >> strip_tac >> gvs[] >>
  gvs[af_extract_val_lit_def, af_extract_sub_val_lit_def, AllCaseEqs()] >>
  rename1 `is_lit_op lit` >> Cases_on `lit` >> gvs[is_lit_op_def] >> metis_tac[]
QED

Triviality af_transform_inst_change:
  af_transform_inst dfg info i <> i ==>
  af_rewrite_inst dfg info i = SOME (af_transform_inst dfg info i)
Proof
  rw[af_transform_inst_def] >>
  Cases_on `af_rewrite_inst dfg info i` >> fs[]
QED

Theorem af_effective_base_walk[local]:
  !R gn seen src target.
    (!x v a l. MEM x (fn_insts gn) /\ MEM v x.inst_outputs /\
     (x.inst_opcode = ASSIGN /\ x.inst_operands = [a] \/
      x.inst_opcode = ADD /\ ~is_lit_op a /\
        (x.inst_operands = [a; Lit l] \/ x.inst_operands = [Lit l; a])) ==>
     RTC R a (Var v)) ==>
    RTC R (af_effective_base (dfg_build_function gn) seen src target) src
Proof
  qx_genl_tac [`R`, `gn`] >>
  qsuff_tac `!dfg seen src target. dfg = dfg_build_function gn ==>
    (!x v a l. MEM x (fn_insts gn) /\ MEM v x.inst_outputs /\
     (x.inst_opcode = ASSIGN /\ x.inst_operands = [a] \/
      x.inst_opcode = ADD /\ ~is_lit_op a /\
        (x.inst_operands = [a; Lit l] \/ x.inst_operands = [Lit l; a])) ==>
     RTC R a (Var v)) ==> RTC R (af_effective_base dfg seen src target) src`
  >- metis_tac[] >>
  ho_match_mp_tac af_effective_base_ind >> rpt gen_tac >> strip_tac >>
  disch_then SUBST_ALL_TAC >> disch_tac >>
  ONCE_REWRITE_TAC[af_effective_base_def] >>
  Cases_on `src = target` >> simp[] >>
  Cases_on `src` >> simp[] >>
  rename1 `RTC R _ (Var v)` >>
  Cases_on `LENGTH (dfg_get_uses (dfg_build_function gn) v) > 1` >> simp[] >>
  Cases_on `dfg_get_def (dfg_build_function gn) v` >> simp[] >>
  rename1 `dfg_get_def (dfg_build_function gn) v = SOME prod` >>
  Cases_on `prod.inst_id IN seen` >> simp[] >>
  drule dfg_build_function_correct >> strip_tac >>
  Cases_on `prod.inst_opcode = ASSIGN` >> simp[]
  >- (Cases_on `prod.inst_operands` >> simp[] >>
      Cases_on `t` >> simp[] >>
      irule relationTheory.RTC_TRANS >> qexists_tac `h` >> conj_tac
      >- (qpat_assum `!v p a tail. _ ==> _`
            (qspecl_then [`v`, `prod`, `h`, `[]`] mp_tac) >>
          simp[] >> disch_then irule >> first_assum ACCEPT_TAC) >>
      qpat_assum `!x v a l. _ ==> RTC R a (Var v)`
        (qspecl_then [`prod`, `v`, `h`, `0w`] mp_tac) >> simp[]) >>
  Cases_on `prod.inst_opcode = ADD` >> simp[] >>
  Cases_on `af_extract_val_lit prod` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  rename1 `RTC R (af_effective_base _ _ a target) (Var v)` >>
  irule relationTheory.RTC_TRANS >> qexists_tac `a` >> conj_tac
  >- (qpat_assum `!v p pair a lit. _ ==> _`
        (qspecl_then [`v`, `prod`, `(a,x1)`, `a`, `x1`] mp_tac) >>
      simp[] >> disch_then irule >> first_assum ACCEPT_TAC) >>
  qpat_assum `!x v a l. _ ==> RTC R a (Var v)` irule >>
      qpat_x_assum `af_extract_val_lit prod = SOME _` mp_tac >>
      simp[af_extract_val_lit_def, AllCaseEqs()] >>
      rpt strip_tac >> rename1 `is_lit_op lit` >>
      Cases_on `lit` >> gvs[is_lit_op_def] >> metis_tac[]
QED

Theorem af_transform_function_chain[local]:
  !fn x v a l.
     MEM x (fn_insts (af_transform_function fn)) /\ MEM v x.inst_outputs /\
     (x.inst_opcode = ASSIGN /\ x.inst_operands = [a] \/
      x.inst_opcode = ADD /\ ~is_lit_op a /\
        (x.inst_operands = [a; Lit l] \/ x.inst_operands = [Lit l; a])) ==>
     RTC
      (\a b. ?i v l.
         MEM i (fn_insts fn) /\ b = Var v /\ MEM v i.inst_outputs /\
         (i.inst_opcode = ASSIGN /\ i.inst_operands = [a] \/
          i.inst_opcode = ADD /\ ~is_lit_op a /\
            (i.inst_operands = [a; Lit l] \/ i.inst_operands = [Lit l; a]) \/
          i.inst_opcode = SUB /\ ~is_lit_op a /\ i.inst_operands = [a; Lit l]))
      a (Var v)
Proof
  gen_tac >>
  qabbrev_tac `edge = \a b. ?i v l.
    MEM i (fn_insts fn) /\ b = Var v /\ MEM v i.inst_outputs /\
    (i.inst_opcode = ASSIGN /\ i.inst_operands = [a] \/
     i.inst_opcode = ADD /\ ~is_lit_op a /\
       (i.inst_operands = [a; Lit l] \/ i.inst_operands = [Lit l; a]) \/
     i.inst_opcode = SUB /\ ~is_lit_op a /\ i.inst_operands = [a; Lit l])` >>
  match_mp_tac (BETA_RULE (Q.SPECL [`\gn. !x v a l.
    MEM x (fn_insts gn) /\ MEM v x.inst_outputs /\
    (x.inst_opcode = ASSIGN /\ x.inst_operands = [a] \/
     x.inst_opcode = ADD /\ ~is_lit_op a /\
       (x.inst_operands = [a; Lit l] \/ x.inst_operands = [Lit l; a])) ==>
    RTC edge a (Var v)`, `fn`] af_transform_function_preserves)) >>
  conj_tac >- (rpt gen_tac >> strip_tac >> irule relationTheory.RTC_SINGLE >>
               simp[Abbr `edge`] >> qexistsl [`x`, `l`] >> simp[]) >>
  qx_genl_tac [`cur`, `b`, `i`] >> strip_tac >>
  qabbrev_tac `old = EL i (EL b fn.fn_blocks).bb_instructions` >>
  qabbrev_tac `info = af_compute_fn_var_info fn` >>
  qabbrev_tac `new = af_transform_inst (dfg_build_function cur) info old` >>
  qabbrev_tac `bb = EL b cur.fn_blocks` >>
  qabbrev_tac `gn = cur with fn_blocks :=
    LUPDATE (bb with bb_instructions := LUPDATE new i bb.bb_instructions) b cur.fn_blocks` >>
  qx_genl_tac [`x`, `v`, `a`, `l`] >>
  disch_then (fn th => assume_tac th >> assume_tac (CONJUNCT1 (CONJUNCT2 th)) >>
    assume_tac (CONJUNCT2 (CONJUNCT2 th)) >> assume_tac (CONJUNCT1 th)) >>
  `MEM bb cur.fn_blocks` by
    (qpat_assum `MAP _ cur.fn_blocks = _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[Abbr `bb`] >> metis_tac[EL_MEM]) >>
  `MEM x (fn_insts cur) \/ x = new` by
    (drule fn_insts_mem_block >> disch_then (qx_choose_then `blk` strip_assume_tac) >>
     `MEM blk (LUPDATE (bb with bb_instructions := LUPDATE new i bb.bb_instructions)
        b cur.fn_blocks)` by fs[Abbr `gn`] >>
     drule MEM_LUPDATE_E >> strip_tac
     >- (`MEM x (LUPDATE new i bb.bb_instructions)` by fs[] >>
         qpat_x_assum `MEM x (LUPDATE _ _ _)` (strip_assume_tac o MATCH_MP MEM_LUPDATE_E) >>
         simp[] >> imp_res_tac MEM_fn_insts >> simp[]) >>
     imp_res_tac MEM_fn_insts >> simp[])
  >- metis_tac[] >>
  `x = af_transform_inst (dfg_build_function cur) info old` by fs[Abbr `new`] >>
  `MEM old (fn_insts fn)` by
    (simp[Abbr `old`] >> irule MEM_fn_insts >> qexists_tac `EL b fn.fn_blocks` >> simp[EL_MEM]) >>
  Cases_on `x = old`
  >- (irule relationTheory.RTC_SINGLE >> simp[Abbr `edge`] >> qexistsl [`x`, `l`] >> gvs[]) >>
  `af_rewrite_inst (dfg_build_function cur) info old = SOME x` by
    metis_tac[af_transform_inst_change] >>
  drule_all af_rewrite_chain_source >> strip_tac >>
  `RTC edge a src` by
    (asm_rewrite_tac[] >> irule af_effective_base_walk >> first_assum ACCEPT_TAC) >>
  `RTC edge src (Var v)` by
    (irule relationTheory.RTC_SINGLE >> simp[Abbr `edge`] >> qexistsl [`old`, `w`] >> simp[]) >>
  metis_tac[relationTheory.RTC_TRANS]
QED

Theorem af_effective_base_chain:
  !fn gn seen src target.
    (!x. MEM x (fn_insts gn) ==>
       MEM x (fn_insts fn) \/ MEM x (fn_insts (af_transform_function fn))) ==>
    RTC
      (\a b. ?i v l.
         MEM i (fn_insts fn) /\ b = Var v /\ MEM v i.inst_outputs /\
         (i.inst_opcode = ASSIGN /\ i.inst_operands = [a] \/
          i.inst_opcode = ADD /\ ~is_lit_op a /\
            (i.inst_operands = [a; Lit l] \/ i.inst_operands = [Lit l; a]) \/
          i.inst_opcode = SUB /\ ~is_lit_op a /\ i.inst_operands = [a; Lit l]))
      (af_effective_base (dfg_build_function gn) seen src target) src
Proof
  rpt gen_tac >> disch_tac >> irule af_effective_base_walk >>
  qx_genl_tac [`x`, `v`, `a`, `l`] >>
  disch_then (fn th => assume_tac (CONJUNCT2 th) >>
    first_x_assum (strip_assume_tac o C MATCH_MP (CONJUNCT1 th)))
  >- (irule relationTheory.RTC_SINGLE >> simp[] >>
      qexistsl [`x`, `l`] >> fs[]) >>
  match_mp_tac (Q.SPECL [`fn`, `x`, `v`, `a`, `l`] af_transform_function_chain) >>
  simp[]
QED

Overload af_inst_image =
  ``\fn i i1. ?cur.
      (!x. MEM x (fn_insts cur) ==>
           MEM x (fn_insts fn) \/ MEM x (fn_insts (af_transform_function fn))) /\
      i1 = af_transform_inst (dfg_build_function cur) (af_compute_fn_var_info fn) i``

Theorem af_transform_blocks:
  !fn.
    LIST_REL (\bb bb'. bb'.bb_label = bb.bb_label /\
        LIST_REL (af_inst_image fn) bb.bb_instructions bb'.bb_instructions)
      fn.fn_blocks (af_transform_function fn).fn_blocks
Proof
  gen_tac >>
  mp_tac (Q.SPEC `fn` af_transform_position) >>
  simp[MAP_EQ_LIST_REL, LIST_REL_EL_EQN] >> strip_tac >>
  qx_gen_tac `b` >> disch_tac >>
  qx_gen_tac `i` >> disch_tac >>
  qpat_assum `!b i. _ ==> ?cur. _`
    (qspecl_then [`b`, `i`] (mp_tac o SIMP_RULE (srw_ss()) [])) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `cur` strip_assume_tac) >>
  qexists_tac `cur` >> simp[] >>
  rpt strip_tac >>
  drule fn_insts_mem_block >> disch_then (qx_choose_then `bb` strip_assume_tac) >>
  qpat_x_assum `MEM bb cur.fn_blocks` (strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
  qpat_x_assum `MEM x bb.bb_instructions` (strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
  rename1 `n < LENGTH cur.fn_blocks` >>
  rename1 `k < LENGTH bb.bb_instructions` >>
  `n < LENGTH fn.fn_blocks /\ n < LENGTH (af_transform_function fn).fn_blocks`
    by fs[] >>
  `k < LENGTH (EL n fn.fn_blocks).bb_instructions /\
    k < LENGTH (EL n (af_transform_function fn).fn_blocks).bb_instructions` by
    (qpat_assum `!n. n < LENGTH cur.fn_blocks ==> _` (qspec_then `n` mp_tac) >>
     qpat_assum `!n. n < LENGTH (af_transform_function fn).fn_blocks ==> _`
       (qspec_then `n` mp_tac) >>
     simp[] >> metis_tac[]) >>
  qpat_assum `!c k. _ ==> _ = if _ then _ else _`
    (qspecl_then [`n`, `k`] mp_tac) >>
  simp[] >> IF_CASES_TAC >> metis_tac[MEM_fn_insts, EL_MEM]
QED

Theorem af_transform_fn_insts:
  !fn. LIST_REL (af_inst_image fn) (fn_insts fn) (fn_insts (af_transform_function fn))
Proof
  gen_tac >> simp[fn_insts_def, fn_insts_blocks_flat] >>
  irule passSharedListTheory.list_rel_flat >>
  mp_tac (Q.SPEC `fn` af_transform_blocks) >>
  simp[LIST_REL_MAP1, LIST_REL_MAP2, LIST_REL_CONJ, fn_insts_def, fn_insts_blocks_flat] >> metis_tac[]
QED
