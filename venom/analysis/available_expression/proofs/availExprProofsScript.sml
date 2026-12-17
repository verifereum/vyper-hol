(*
 * Available Expression Analysis — Proofs (internal)
 *
 * Proofs for lattice, canonicalization, and transfer properties.
 * Consumers import them through availExprAnalysisScript.sml.
 *)

Theory availExprProofs
Ancestors
  availExprDefs rich_list

(* ===== avail_add ===== *)

Theorem avail_add_FDOM:
  ∀ae expr inst. FDOM (avail_add ae expr inst) = expr INSERT FDOM ae
Proof
  rw[avail_add_def] >> CASE_TAC >> simp[]
QED

Theorem avail_add_lookup_same:
  ∀ae expr inst.
    FLOOKUP ae expr = NONE ⇒
    FLOOKUP (avail_add ae expr inst) expr = SOME [inst]
Proof
  rw[avail_add_def, finite_mapTheory.FLOOKUP_UPDATE]
QED

(* Adding to an existing key appends to the instruction list *)
Theorem avail_add_lookup_existing:
  ∀ae expr inst insts.
    FLOOKUP ae expr = SOME insts ⇒
    FLOOKUP (avail_add ae expr inst) expr = SOME (insts ++ [inst])
Proof
  rw[avail_add_def, finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem avail_add_lookup_other:
  ∀ae expr expr' inst.
    expr' ≠ expr ⇒
    FLOOKUP (avail_add ae expr inst) expr' = FLOOKUP ae expr'
Proof
  rw[avail_add_def] >> CASE_TAC >>
  simp[finite_mapTheory.FLOOKUP_UPDATE]
QED

(* ===== Kill / Remove-Effect ===== *)

Theorem avail_remove_effect_empty:
  ∀ae. avail_remove_effect ae empty_effects = ae
Proof
  simp[avail_remove_effect_def]
QED

(* Root-only effects: preserves if root effects are disjoint *)
Theorem avail_remove_effect_preserves:
  ∀ae expr eff insts.
    FLOOKUP ae expr = SOME insts ∧
    DISJOINT (root_effects expr) eff ⇒
    FLOOKUP (avail_remove_effect ae eff) expr = SOME insts
Proof
  rw[avail_remove_effect_def] >>
  simp[finite_mapTheory.FLOOKUP_DRESTRICT] >>
  fs[finite_mapTheory.FLOOKUP_DEF]
QED

(* Root-only effects: kills if root effects overlap *)
Theorem avail_remove_effect_kills:
  ∀ae expr eff insts.
    FLOOKUP ae expr = SOME insts ∧
    ¬DISJOINT (root_effects expr) eff ⇒
    FLOOKUP (avail_remove_effect ae eff) expr = NONE
Proof
  rw[avail_remove_effect_def]
  >- metis_tac[venomEffectsTheory.empty_effects_def,
               pred_setTheory.DISJOINT_EMPTY] >>
  simp[finite_mapTheory.FLOOKUP_DRESTRICT]
QED

Theorem avail_remove_effect_FDOM_SUBSET:
  ∀ae eff. FDOM (avail_remove_effect ae eff) ⊆ FDOM ae
Proof
  rw[avail_remove_effect_def, finite_mapTheory.FDOM_DRESTRICT,
     pred_setTheory.SUBSET_DEF, pred_setTheory.IN_INTER]
QED

(* ===== Meet / Lattice ===== *)

Theorem avail_meet_two_FDOM_SUBSET:
  FDOM (avail_meet_two a b) ⊆ FDOM a ∩ FDOM b
Proof
  rw[avail_meet_two_def, finite_mapTheory.FDOM_DRESTRICT,
     finite_mapTheory.FMAP_MAP2_THM, pred_setTheory.SUBSET_DEF]
QED

Theorem avail_meet_two_FDOM_SUBSET_l:
  ∀a b. FDOM (avail_meet_two a b) ⊆ FDOM a
Proof
  metis_tac[avail_meet_two_FDOM_SUBSET, pred_setTheory.INTER_SUBSET,
            pred_setTheory.SUBSET_TRANS]
QED

Theorem avail_meet_two_FDOM_SUBSET_r:
  ∀a b. FDOM (avail_meet_two a b) ⊆ FDOM b
Proof
  metis_tac[avail_meet_two_FDOM_SUBSET, pred_setTheory.INTER_SUBSET,
            pred_setTheory.SUBSET_TRANS]
QED

Theorem avail_block_input_eq_pred_meet:
  (entry = SOME lbl ⇒ cfg_preds_of cfg lbl = []) ⇒
  avail_block_input cfg entry st lbl =
    case MAP (avail_block_output st) (cfg_preds_of cfg lbl) of
      [] => avail_empty
    | out :: rest => FOLDL avail_meet_two out rest
Proof
  Cases_on `entry = SOME lbl` >> simp[avail_block_input_def]
QED

(* ===== Transfer ===== *)

Theorem avail_transfer_inst_skip_pair:
  ∀ctx inst ae st.
    (is_pseudo inst.inst_opcode ∨
     inst.inst_opcode = ASSIGN ∨
     is_terminator inst.inst_opcode) ⇒
    avail_transfer_inst ctx (ae, st) inst = (ae, st)
Proof
  simp[avail_transfer_inst_def]
QED

Theorem avail_remove_conflicts_FDOM_SUBSET:
  ∀ctx inst ae. FDOM (avail_remove_conflicts ctx inst ae) ⊆ FDOM ae
Proof
  rw[avail_remove_conflicts_def, avail_remove_effect_def,
     finite_mapTheory.FDOM_DRESTRICT, pred_setTheory.SUBSET_DEF,
     pred_setTheory.IN_INTER] >> fs[]
QED

Theorem avail_remove_conflicts_lookup_subset:
  FLOOKUP (avail_remove_conflicts ctx inst ae) expr = SOME sources ⇒
  FLOOKUP ae expr = SOME sources
Proof
  rw[avail_remove_conflicts_def, avail_remove_effect_def,
     finite_mapTheory.FLOOKUP_DRESTRICT] >>
  gvs[AllCaseEqs(), finite_mapTheory.FLOOKUP_DRESTRICT]
QED

Theorem avail_remove_conflicts_lookup:
  FLOOKUP (avail_remove_conflicts ctx inst ae) key = SOME xs ⇔
  FLOOKUP ae key = SOME xs ∧
  DISJOINT (root_effects key) (write_effects inst.inst_opcode DIFF avail_loc_effects) ∧
  (DISJOINT (write_effects inst.inst_opcode) avail_loc_effects ∨
   root_effects key = empty_effects ∨
   ∀src rest. xs = src::rest ⇒ ¬avail_loc_conflict ctx inst src)
Proof
  Cases_on `FLOOKUP ae key`
  >- (simp[] >> strip_tac >> drule avail_remove_conflicts_lookup_subset >> simp[]) >>
  Cases_on `xs` >> Cases_on `x` >>
  simp[avail_remove_conflicts_def, avail_remove_effect_def] >>
  rpt (IF_CASES_TAC >>
       gvs[finite_mapTheory.FLOOKUP_DRESTRICT, finite_mapTheory.TO_FLOOKUP,
           venomEffectsTheory.empty_effects_def, AllCaseEqs()]) >>
  eq_tac >> strip_tac >> gvs[]
QED

Theorem avail_transfer_inst_nonidempotent_no_new_keys:
  ∀ctx inst ae st.
    is_nonidempotent inst.inst_opcode ⇒
    FDOM (FST (avail_transfer_inst ctx (ae, st) inst)) ⊆ FDOM ae
Proof
  rw[avail_transfer_inst_def, avail_nonidempotent_def,
     avail_remove_conflicts_FDOM_SUBSET] >>
  BasicProvers.PURE_FULL_CASE_TAC >>
  fs[pairTheory.FORALL_PROD, avail_remove_conflicts_FDOM_SUBSET] >>
  pairarg_tac >> simp[avail_remove_conflicts_FDOM_SUBSET]
QED

Theorem avail_transfer_inst_table:
  ¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
  ¬is_terminator inst.inst_opcode ∧ LENGTH inst.inst_outputs ≤ 1 ∧
  ¬avail_nonidempotent inst.inst_opcode ∧ ¬avail_self_conflict ctx inst ∧
  avail_transfer_inst ctx (ae, st) inst = (out, st') ⇒
  ∃key. avail_result_key st' inst = SOME key ∧
        out = avail_add (avail_remove_conflicts ctx inst ae) key inst
Proof
  strip_tac >>
  qpat_x_assum `avail_transfer_inst _ _ _ = _` mp_tac >>
  simp[avail_transfer_inst_def] >>
  Cases_on `avail_get_source ae (avail_key ctx.ac_dfg st.aw_reps inst)` >>
  simp[] >- (strip_tac >> gvs[avail_result_key_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  rename1 `avail_get_source _ _ = SOME src` >>
  Cases_on `FLOOKUP st.aw_reps src.inst_id` >>
  simp[] >- (strip_tac >> gvs[avail_result_key_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  rename1 `FLOOKUP st.aw_reps src.inst_id = SOME token` >>
  Cases_on `FLOOKUP st.aw_keys token` >>
  simp[] >> strip_tac >>
  gvs[avail_result_key_def, finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem avail_transfer_inst_result_key:
  ¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
  ¬is_terminator inst.inst_opcode ∧ LENGTH inst.inst_outputs ≤ 1 ∧
  key = avail_key ctx.ac_dfg st.aw_reps inst ∧
  avail_transfer_inst ctx (ae,st) inst = (out,st') ⇒
  avail_result_key st' inst =
    case OPTION_BIND (avail_get_source ae key) (avail_result_key st) of
      NONE => SOME key
    | SOME existing => SOME existing
Proof
  strip_tac >>
  qpat_x_assum `avail_transfer_inst _ _ _ = _` mp_tac >>
  simp[avail_transfer_inst_def, avail_result_key_def] >>
  Cases_on `avail_get_source ae (avail_key ctx.ac_dfg st.aw_reps inst)` >>
  simp[] >- (strip_tac >> gvs[avail_result_key_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  rename1 `avail_get_source _ _ = SOME src` >>
  Cases_on `FLOOKUP st.aw_reps src.inst_id` >>
  simp[] >- (strip_tac >> gvs[avail_result_key_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  rename1 `FLOOKUP st.aw_reps src.inst_id = SOME token` >>
  Cases_on `FLOOKUP st.aw_keys token` >> simp[] >>
  strip_tac >> gvs[avail_result_key_def, finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem avail_transfer_inst_key_extension:
  (∀tok. tok ∈ FDOM st.aw_keys ⇒ tok < st.aw_next) ∧
  avail_transfer_inst ctx (ae,st) inst = (out,st') ⇒
  st.aw_keys ⊑ st'.aw_keys ∧ st.aw_next ≤ st'.aw_next ∧
  ∀tok. tok ∈ FDOM st'.aw_keys ⇒ tok < st'.aw_next
Proof
  strip_tac >>
  qpat_x_assum `avail_transfer_inst _ _ _ = _` mp_tac >>
  simp[avail_transfer_inst_def] >>
  Cases_on `is_pseudo inst.inst_opcode ∨ inst.inst_opcode = ASSIGN ∨
            is_terminator inst.inst_opcode` >> simp[]
  >- (strip_tac >> gvs[]) >>
  Cases_on `LENGTH inst.inst_outputs > 1` >> simp[]
  >- (strip_tac >> gvs[]) >>
  Cases_on `OPTION_BIND (avail_get_source ae (avail_key ctx.ac_dfg st.aw_reps inst))
    (λsrc. OPTION_BIND (FLOOKUP st.aw_reps src.inst_id)
      (λtoken. OPTION_MAP ($,token) (FLOOKUP st.aw_keys token)))`
  >- (simp[] >> strip_tac >>
      `st.aw_next ∉ FDOM st.aw_keys` by (strip_tac >> res_tac >> decide_tac) >>
      gvs[finite_mapTheory.FDOM_FUPDATE, finite_mapTheory.SUBMAP_FUPDATE] >>
      rpt strip_tac >> res_tac >> decide_tac) >>
  PairCases_on `x` >> simp[] >> strip_tac >> gvs[]
QED

Theorem avail_transfer_inst_other_rep:
  id ≠ inst.inst_id ⇒
  FLOOKUP (SND (avail_transfer_inst ctx (ae,st) inst)).aw_reps id =
  FLOOKUP st.aw_reps id
Proof
  simp[avail_transfer_inst_def] >>
  rw[] >> pairarg_tac >> gvs[finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem avail_transfer_inst_other_key:
  (∀id tok. FLOOKUP st.aw_reps id = SOME tok ⇒ tok ∈ FDOM st.aw_keys) ∧
  (∀tok. tok ∈ FDOM st.aw_keys ⇒ tok < st.aw_next) ∧
  avail_transfer_inst ctx (ae,st) inst = (out,st') ∧
  other.inst_id ≠ inst.inst_id ⇒
  avail_result_key st' other = avail_result_key st other
Proof
  strip_tac >>
  `FLOOKUP st'.aw_reps other.inst_id = FLOOKUP st.aw_reps other.inst_id` by
    metis_tac[avail_transfer_inst_other_rep, pairTheory.SND] >>
  drule_all avail_transfer_inst_key_extension >> strip_tac >>
  simp[avail_result_key_def] >> Cases_on `FLOOKUP st.aw_reps other.inst_id` >> simp[] >>
  rename1 `FLOOKUP st.aw_reps other.inst_id = SOME tok` >>
  `tok ∈ FDOM st.aw_keys` by metis_tac[] >>
  `∃key. FLOOKUP st.aw_keys tok = SOME key` by simp[finite_mapTheory.FLOOKUP_DEF] >>
  drule_all finite_mapTheory.FLOOKUP_SUBMAP >> simp[]
QED

Theorem avail_transfer_inst_reps_have_keys:
  (∀id tok. FLOOKUP st.aw_reps id = SOME tok ⇒ tok ∈ FDOM st.aw_keys) ∧
  avail_transfer_inst ctx (ae,st) inst = (out,st') ⇒
  ∀id tok. FLOOKUP st'.aw_reps id = SOME tok ⇒ tok ∈ FDOM st'.aw_keys
Proof
  strip_tac >>
  qpat_x_assum `avail_transfer_inst _ _ _ = _` mp_tac >>
  simp[avail_transfer_inst_def] >>
  Cases_on `is_pseudo inst.inst_opcode ∨ inst.inst_opcode = ASSIGN ∨
            is_terminator inst.inst_opcode` >> simp[]
  >- (strip_tac >> gvs[]) >>
  Cases_on `LENGTH inst.inst_outputs > 1` >> simp[]
  >- (strip_tac >> gvs[]) >>
  Cases_on `avail_get_source ae (avail_key ctx.ac_dfg st.aw_reps inst)` >>
  simp[] >- (strip_tac >> gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
     rpt gen_tac >> IF_CASES_TAC >> simp[] >> metis_tac[]) >>
  rename1 `avail_get_source _ _ = SOME src` >>
  Cases_on `FLOOKUP st.aw_reps src.inst_id` >>
  simp[] >- (strip_tac >> gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
     rpt gen_tac >> IF_CASES_TAC >> simp[] >> metis_tac[]) >>
  rename1 `FLOOKUP st.aw_reps src.inst_id = SOME token` >>
  Cases_on `FLOOKUP st.aw_keys token` >> simp[] >>
  strip_tac >> gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[] >> metis_tac[]
QED

(* ===== Expression Effects ===== *)

Theorem expr_effects_var:
  ∀v. expr_effects (ExprVar v) = empty_effects
Proof
  simp[expr_effects_def]
QED

Theorem expr_effects_lit:
  ∀l. expr_effects (ExprLit l) = empty_effects
Proof
  simp[expr_effects_def]
QED

Theorem expr_effects_label:
  ∀l. expr_effects (ExprLabel l) = empty_effects
Proof
  simp[expr_effects_def]
QED

Theorem expr_effects_pure_op:
  ∀op args.
    read_effects op = empty_effects ∧
    write_effects op = empty_effects ∧
    EVERY (λe. expr_effects e = empty_effects) args ⇒
    expr_effects (ExprOp op args) = empty_effects
Proof
  rpt gen_tac >> strip_tac >>
  simp[expr_effects_def] >>
  Induct_on `args` >> rw[] >>
  fs[listTheory.EVERY_DEF]
QED

(* ===== expr_leq total order properties ===== *)

(* expr_leq is antisymmetric *)
Theorem expr_leq_antisym[local]:
  (∀x y. expr_leq x y ∧ expr_leq y x ⇒ x = y) ∧
  (∀l1 l2. expr_list_leq l1 l2 ∧ expr_list_leq l2 l1 ⇒ l1 = l2)
Proof
  ho_match_mp_tac expr_leq_ind >> simp[expr_leq_def] >>
  rpt conj_tac >| [
    rw[stringTheory.string_le_def] >> metis_tac[stringTheory.string_lt_antisym],
    rw[] >> metis_tac[wordsTheory.w2n_11, arithmeticTheory.LESS_EQUAL_ANTISYM],
    rw[stringTheory.string_le_def] >> metis_tac[stringTheory.string_lt_antisym],
    rw[] >> `opcode2num op1 = opcode2num op2` by DECIDE_TAC >>
      fs[venomInstTheory.opcode2num_11],
    Cases_on `l2` >> simp[expr_leq_def],
    rw[] >> fs[]
  ]
QED

(* expr_leq is total *)
Theorem expr_leq_total[local]:
  (∀x y. expr_leq x y ∨ expr_leq y x) ∧
  (∀l1 l2. expr_list_leq l1 l2 ∨ expr_list_leq l2 l1)
Proof
  ho_match_mp_tac expr_leq_ind >> simp[expr_leq_def] >>
  rpt conj_tac >| [
    rw[stringTheory.string_le_def] >> metis_tac[stringTheory.string_lt_cases],
    rw[stringTheory.string_le_def] >> metis_tac[stringTheory.string_lt_cases],
    rw[] >> `opcode2num op1 < opcode2num op2 ∨
             opcode2num op1 = opcode2num op2 ∨
             opcode2num op2 < opcode2num op1` by DECIDE_TAC >>
      fs[] >> metis_tac[],
    rw[] >> metis_tac[]
  ]
QED

(* expr_leq is transitive *)
Theorem expr_leq_trans[local]:
  (∀x y z. expr_leq x y ∧ expr_leq y z ⇒ expr_leq x z) ∧
  (∀l1 l2 l3. expr_list_leq l1 l2 ∧ expr_list_leq l2 l3 ⇒ expr_list_leq l1 l3)
Proof
  ho_match_mp_tac
    (legacyInduction.mutual_ind_from_ops
       (TypeBase.set_induction_of ``:avail_expr``)) >>
  rpt conj_tac >| [
    (* ExprVar *)
    Cases_on `y` >> Cases_on `z` >> simp[expr_leq_def] >>
    rw[stringTheory.string_le_def] >>
    metis_tac[stringTheory.string_lt_trans, stringTheory.string_lt_cases],
    (* ExprLit *)
    Cases_on `y` >> Cases_on `z` >> simp[expr_leq_def],
    (* ExprLabel *)
    Cases_on `y` >> Cases_on `z` >> simp[expr_leq_def] >>
    rw[stringTheory.string_le_def] >>
    metis_tac[stringTheory.string_lt_trans, stringTheory.string_lt_cases],
    (* ExprOp *)
    rw[] >> Cases_on `y` >> Cases_on `z` >> fs[expr_leq_def] >>
    `opcode2num o' < opcode2num o'' ∨
     opcode2num o' = opcode2num o''` by DECIDE_TAC >| [
      DISJ1_TAC >> DECIDE_TAC,
      `opcode2num o'' < opcode2num o'³' ∨
       opcode2num o'' = opcode2num o'³'` by DECIDE_TAC >| [
        DISJ1_TAC >> DECIDE_TAC,
        DISJ2_TAC >> metis_tac[]
      ]
    ],
    (* ExprRef *)
    Cases_on `y` >> Cases_on `z` >> simp[expr_leq_def],
    (* [] *)
    simp[expr_leq_def],
    (* x::l1 *)
    rw[] >> Cases_on `l2` >> Cases_on `l3` >> fs[expr_leq_def] >>
    Cases_on `x = h` >> Cases_on `h = h'` >> fs[] >-
      (first_x_assum (qspecl_then [`t`, `t'`] mp_tac) >> simp[]) >>
    `expr_leq x h'` by (first_x_assum (qspecl_then [`h`, `h'`] mp_tac) >> simp[]) >>
    Cases_on `x = h'` >> fs[] >>
    `h = h'` by metis_tac[CONJUNCT1 expr_leq_antisym] >> fs[]
  ]
QED

(* ===== Canonicalization ===== *)

(* ML-level: establish expr_leq is a total order for QSORT reasoning *)
val expr_leq_total_order =
  let
    fun mk_prop def thm =
      EQ_MP (SYM (Q.SPEC `expr_leq`
        (INST_TYPE [alpha |-> ``:avail_expr``] def)))
        (CONJUNCT1 thm)
  in
    CONJ (mk_prop relationTheory.total_def expr_leq_total)
         (CONJ (mk_prop relationTheory.transitive_def expr_leq_trans)
               (mk_prop relationTheory.antisymmetric_def expr_leq_antisym))
  end;

val qsort_expr_perm = MATCH_MP sortingTheory.QSORT_eq_if_PERM expr_leq_total_order;

val qsort_expr_idem = prove(
  ``!l. QSORT expr_leq (QSORT expr_leq l) = QSORT expr_leq l``,
  rw[qsort_expr_perm] >>
  metis_tac[sortingTheory.QSORT_PERM, sortingTheory.PERM_SYM]);

val map_fixpoint = prove(
  ``!f l. EVERY (\x. f x = x) l ==> (MAP f l = l)``,
  Induct_on `l` >> rw[]);

val map_idem_pointwise = prove(
  ``!f l. MAP f (MAP f l) = MAP f l ==> !x. MEM x (MAP f l) ==> (f x = x)``,
  rw[listTheory.MEM_MAP] >>
  `MAP (f o f) l = MAP f l` by fs[GSYM listTheory.MAP_MAP_o] >>
  fs[listTheory.MAP_EQ_f, combinTheory.o_DEF]);

val map_qsort_idem = prove(
  ``!f R l. MAP f (MAP f l) = MAP f l ==>
    (MAP f (QSORT R (MAP f l)) = QSORT R (MAP f l))``,
  rw[] >>
  match_mp_tac map_fixpoint >>
  rw[listTheory.EVERY_MEM] >>
  imp_res_tac map_idem_pointwise >>
  metis_tac[sortingTheory.QSORT_MEM]);

Theorem canon_expr_idempotent:
  ∀e. canon_expr (canon_expr e) = canon_expr e
Proof
  ho_match_mp_tac avail_expr_induction >> rpt conj_tac >>
  rw[canon_expr_def] >>
  Cases_on `is_commutative o'` >> simp[canon_expr_def] >| [
    `MAP canon_expr (MAP canon_expr l) = MAP canon_expr l`
      by simp[listTheory.MAP_MAP_o, listTheory.MAP_EQ_f, combinTheory.o_DEF] >>
    imp_res_tac (ISPECL [``canon_expr``, ``expr_leq``] map_qsort_idem) >>
    CONV_TAC (DEPTH_CONV ETA_CONV) >> fs[qsort_expr_idem],
    CONV_TAC (DEPTH_CONV ETA_CONV) >>
    simp[listTheory.MAP_MAP_o, listTheory.MAP_EQ_f, combinTheory.o_DEF]
  ]
QED

Theorem canon_expr_comm:
  ∀op a b.
    is_commutative op ⇒
    canon_expr (ExprOp op [a; b]) = canon_expr (ExprOp op [b; a])
Proof
  rw[canon_expr_def, sortingTheory.QSORT_DEF,
     sortingTheory.PARTITION_DEF, sortingTheory.PART_DEF] >>
  metis_tac[CONJUNCT1 expr_leq_antisym, CONJUNCT1 expr_leq_total]
QED

Theorem mk_expr_canonical:
  ∀dfg inst. canon_expr (mk_expr dfg inst) = mk_expr dfg inst
Proof
  rw[mk_expr_def, mk_operand_expr_def, canon_expr_idempotent]
QED

(* ===== Query API ===== *)

Theorem avail_get_expression_diff:
  ∀fn lbl idx inst expr src.
    avail_get_expression fn lbl idx inst = SOME (expr, src) ⇒
    src.inst_id ≠ inst.inst_id
Proof
  rw[avail_get_expression_def] >>
  BasicProvers.FULL_CASE_TAC >> gvs[]
QED

Theorem avail_get_expression_snapshot:
  ∀fn lbl idx inst expr src.
    avail_get_expression fn lbl idx inst = SOME (expr, src) ⇒
    ∃insts. FLOOKUP (ae_lookup_inst fn lbl idx).as_exprs expr = SOME insts ∧
            MEM src insts
Proof
  rw[avail_get_expression_def] >>
  fs[ae_lookup_inst_def, avail_unwrap_def, avail_get_source_def] >>
  rpt (BasicProvers.FULL_CASE_TAC >> fs[listTheory.MEM])
QED

(* Source membership boundaries, independent of execution semantics. *)
Theorem avail_add_source_member:
  !ae e0 inst e i.
    (?xs. FLOOKUP (avail_add ae e0 inst) e = SOME xs /\ MEM i xs) <=>
    (?xs. FLOOKUP ae e = SOME xs /\ MEM i xs) \/ (e = e0 /\ i = inst)
Proof
  rpt gen_tac >> Cases_on `e = e0` >>
  Cases_on `FLOOKUP ae e0` >>
  simp[avail_add_def, finite_mapTheory.FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem avail_remove_effect_source_member:
  !ae eff e i.
    (?xs. FLOOKUP (avail_remove_effect ae eff) e = SOME xs /\ MEM i xs) <=>
    (?xs. FLOOKUP ae e = SOME xs /\ MEM i xs) /\
    DISJOINT (root_effects e) eff
Proof
  rpt gen_tac >> Cases_on `eff = empty_effects`
  >- simp[avail_remove_effect_def, venomEffectsTheory.empty_effects_def] >>
  simp[avail_remove_effect_def, finite_mapTheory.FLOOKUP_DRESTRICT] >>
  Cases_on `FLOOKUP ae e` >>
  gvs[finite_mapTheory.FLOOKUP_DEF] >>
  Cases_on `DISJOINT (root_effects e) eff` >> simp[]
QED

Theorem avail_meet_two_lookup:
  FLOOKUP (avail_meet_two a b) expr =
    case (FLOOKUP a expr, FLOOKUP b expr) of
      (SOME xs, SOME ys) =>
        (case FILTER (λinst. MEM inst ys) xs of
           [] => NONE
         | sources => SOME sources)
    | _ => NONE
Proof
  simp[avail_meet_two_def, finite_mapTheory.FLOOKUP_DRESTRICT,
       finite_mapTheory.FLOOKUP_FMAP_MAP2, finite_mapTheory.TO_FLOOKUP] >>
  Cases_on `FLOOKUP b expr` >> Cases_on `FLOOKUP a expr` >>
  fs[] >> rename1 `FILTER (λinst. MEM inst ys) xs` >>
  Cases_on `FILTER (λinst. MEM inst ys) xs` >> simp[]
QED

Theorem avail_meet_two_source_member:
  !a b e i.
    (?xs. FLOOKUP (avail_meet_two a b) e = SOME xs /\ MEM i xs) <=>
    (?xs. FLOOKUP a e = SOME xs /\ MEM i xs) /\
    (?xs. FLOOKUP b e = SOME xs /\ MEM i xs)
Proof
  rpt gen_tac >>
  Cases_on `FLOOKUP a e` >> Cases_on `FLOOKUP b e` >>
  simp[avail_meet_two_lookup] >> rename1 `FLOOKUP a e = SOME xs` >>
  rename1 `FLOOKUP b e = SOME ys` >>
  `MEM i (FILTER (λinst. MEM inst ys) xs) ⇔ MEM i xs ∧ MEM i ys`
    by simp[listTheory.MEM_FILTER, CONJ_COMM] >>
  Cases_on `FILTER (λinst. MEM inst ys) xs` >>
  fs[] >> metis_tac[]
QED

Theorem avail_transfer_inst_sources:
  avail_transfer_inst ctx (ae, st) inst = (out, st') ⇒
  ((∃xs. FLOOKUP out key = SOME xs ∧ MEM src xs) ⇔
   if is_pseudo inst.inst_opcode ∨ inst.inst_opcode = ASSIGN ∨
      is_terminator inst.inst_opcode then
     ∃xs. FLOOKUP ae key = SOME xs ∧ MEM src xs
   else
     (∃xs. FLOOKUP (avail_remove_conflicts ctx inst ae) key = SOME xs ∧ MEM src xs) ∨
     (LENGTH inst.inst_outputs ≤ 1 ∧ ¬avail_nonidempotent inst.inst_opcode ∧
      ¬avail_self_conflict ctx inst ∧ avail_result_key st' inst = SOME key ∧
      src = inst))
Proof
  strip_tac >>
  Cases_on `is_pseudo inst.inst_opcode ∨ inst.inst_opcode = ASSIGN ∨
            is_terminator inst.inst_opcode` >>
  simp[] >- metis_tac[avail_transfer_inst_skip_pair, pairTheory.PAIR_EQ] >>
  Cases_on `LENGTH inst.inst_outputs > 1`
  >- gvs[avail_transfer_inst_def] >>
  Cases_on `avail_nonidempotent inst.inst_opcode ∨ avail_self_conflict ctx inst`
  >- (gvs[avail_transfer_inst_def] >>
      pairarg_tac >> gvs[] >> metis_tac[]) >>
  gvs[arithmeticTheory.NOT_LESS] >>
  `∃chosen. avail_result_key st' inst = SOME chosen ∧
            out = avail_add (avail_remove_conflicts ctx inst ae) chosen inst`
    by (irule avail_transfer_inst_table >> simp[arithmeticTheory.NOT_LESS] >>
        qexists_tac `st` >> simp[]) >>
  gvs[avail_add_source_member] >> metis_tac[]
QED

Theorem avail_transfer_inst_source_origin:
  FLOOKUP (FST (avail_transfer_inst ctx (ae, st) inst)) key = SOME sources ∧
  MEM src sources ⇒
  (∃before. FLOOKUP ae key = SOME before ∧ MEM src before) ∨ src = inst
Proof
  Cases_on `avail_transfer_inst ctx (ae, st) inst` >> simp[] >> strip_tac >>
  drule avail_transfer_inst_sources >> strip_tac >>
  Cases_on `is_pseudo inst.inst_opcode ∨ inst.inst_opcode = ASSIGN ∨
            is_terminator inst.inst_opcode` >>
  fs[] >> metis_tac[avail_remove_conflicts_lookup_subset]
QED

(* Proof-only occurrence classification, not an executable transfer. *)
Definition avail_source_survives_def:
  avail_source_survives e inst <=>
    is_pseudo inst.inst_opcode \/ inst.inst_opcode = ASSIGN \/
    is_terminator inst.inst_opcode \/
    DISJOINT (root_effects e) (write_effects inst.inst_opcode)
End

Definition avail_source_birth_def:
  avail_source_birth d e src inst <=>
    ~(is_pseudo inst.inst_opcode \/ inst.inst_opcode = ASSIGN \/
      is_terminator inst.inst_opcode) /\
    LENGTH inst.inst_outputs <= 1 /\
    ~avail_nonidempotent inst.inst_opcode /\
    ~has_conflicting_effects inst.inst_opcode /\
    e = mk_expr d inst /\ src = inst
End

Theorem avail_transfer_fold_source_origin:
  ∀insts ae st key src sources.
    FLOOKUP (FST (FOLDL (avail_transfer_inst ctx) (ae, st) insts)) key =
      SOME sources ∧ MEM src sources ⇒
    (∃before. FLOOKUP ae key = SOME before ∧ MEM src before) ∨ MEM src insts
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `avail_transfer_inst ctx (ae, st) h` >>
  strip_tac >> gvs[] >>
  metis_tac[avail_transfer_inst_source_origin, pairTheory.FST]
QED

Definition avail_sublist_def:
  avail_sublist (a : avail_exprs) b <=>
    !expr xs. FLOOKUP a expr = SOME xs ==>
      ?ys. FLOOKUP b expr = SOME ys /\ sublist xs ys
End

Theorem sublist_filter_weaken[local]:
  (!x. p x ==> q x) /\ sublist xs ys ==>
  sublist (FILTER p xs) (FILTER q ys)
Proof
  strip_tac >> pop_assum mp_tac >> qid_spec_tac `ys` >>
  qid_spec_tac `xs` >> ho_match_mp_tac sublist_induct >>
  simp[sublist_nil] >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!x. p x ==> q x` (qspec_then `h` assume_tac) >>
      Cases_on `p h` >> Cases_on `q h` >>
      gvs[GSYM sublist_cons] >> irule sublist_cons_include >> simp[]) >>
  rpt strip_tac >> Cases_on `q h` >> simp[] >>
  irule sublist_cons_include >> simp[]
QED

Theorem avail_meet_two_sublist:
  avail_sublist a a' /\ avail_sublist b b' ==>
  avail_sublist (avail_meet_two a b) (avail_meet_two a' b')
Proof
  rw[avail_sublist_def, avail_meet_two_lookup] >>
  Cases_on `FLOOKUP a expr` >> Cases_on `FLOOKUP b expr` >> fs[] >>
  rename1 `FLOOKUP a expr = SOME left` >>
  rename1 `FLOOKUP b expr = SOME right` >>
  Cases_on `FILTER (λi. MEM i right) left` >> gvs[] >>
  qpat_x_assum `!k vs. FLOOKUP a k = SOME vs ==> _` drule >>
  qpat_x_assum `!k vs. FLOOKUP b k = SOME vs ==> _` drule >>
  rpt strip_tac >> gvs[] >>
  rename1 `FLOOKUP a' expr = SOME xs'` >>
  rename1 `FLOOKUP b' expr = SOME ys'` >>
  `sublist (FILTER (λi. MEM i right) left) (FILTER (λi. MEM i ys') xs')` by
    (irule sublist_filter_weaken >> metis_tac[sublist_mem]) >>
  Cases_on `FILTER (λi. MEM i ys') xs'` >>
  gvs[] >> drule sublist_length >> simp[]
QED
