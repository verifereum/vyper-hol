(*
 * Branch Optimization Pass — Proofs
 *
 * The source run keeps the guarded ISZERO fact at each SSA boundary.
 * The transformed run agrees on variables outside the fresh set.
 *)

Theory branchOptProofs
Ancestors
  venomFnInstsProofs execEquivProofs branchOptDefs passSimulationDefs passSimulationProps stateEquiv
  stateEquivProps execEquivParamProps venomInstProps venomExecProps
  dfgAnalysisProps venomState venomWf venomExecSemantics venomExecProofs
  pred_set arithmetic list rich_list finite_map
  passTransform branchOptBoundary ssaBoundaryState blockPrefixEquiv branchOptCheckProofs

(* Select only the proved dispatch equations used by this pass. *)
val step_inst_base_opcode_rewrites = let
  fun key th = let
    val (_, body) = strip_forall (concl th)
    val (guard, _) = dest_imp body
  in rhs guard end
in map (fn th => (key th, th))
  (CONJUNCTS venomExecSemanticsTheory.step_inst_base_opcode_eqs) end;

fun step_inst_base_for opc =
  #2 (valOf (List.find (fn (key, _) => aconv key opc)
    step_inst_base_opcode_rewrites));

(* Dispatch/shape reduction only: word and state payloads stay opaque. *)
val branch_step_ss = pure_ss ++ boolSimps.BOOL_ss ++
  simpLib.type_ssfrag ``:instruction`` ++
  simpLib.type_ssfrag ``:operand`` ++
  simpLib.type_ssfrag ``:operand list`` ++
  simpLib.type_ssfrag ``:bytes32 option`` ++ rewrites
    [venomInstTheory.instruction_accfupds, combinTheory.K_THM, LET_THM];

(* ===== Label Preservation ===== *)

Theorem branch_opt_block_label:
  !dfg live_at bb. (branch_opt_block dfg live_at bb).bb_label = bb.bb_label
Proof
  rw[branch_opt_block_def, LET_THM] >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  simp[venomInstTheory.basic_block_component_equality]
QED

(* ===== Function as function_map_transform ===== *)

Theorem branch_opt_as_fmt:
  !live_at fn.
    branch_opt_function live_at fn =
    function_map_transform (branch_opt_block (dfg_build_function fn) live_at) fn
Proof
  rw[branch_opt_function_def, function_map_transform_def, LET_THM]
QED

Definition bo_iszero_inv_def:
  bo_iszero_inv dfg s <=>
    !v iszero_inst input_op.
      dfg_get_def dfg v = SOME iszero_inst /\
      iszero_inst.inst_opcode = ISZERO /\
      iszero_inst.inst_operands = [input_op] ==>
      ?input_val.
        eval_operand input_op s = SOME input_val /\
        lookup_var v s = SOME (bool_to_word (input_val = 0w))
End

(* ===== Per-Block Simulation ===== *)

(* Key lemma: JNZ with ISZERO-inverted condition produces same result *)
Theorem jnz_iszero_equiv[local]:
  !inst1 inst2 v input_op fst_lbl snd_lbl input_val st.
    inst1.inst_opcode = JNZ /\
    inst1.inst_operands = [Var v; Label fst_lbl; Label snd_lbl] /\
    inst2.inst_opcode = JNZ /\
    inst2.inst_operands = [input_op; Label snd_lbl; Label fst_lbl] /\
    lookup_var v st = SOME (bool_to_word (input_val = 0w)) /\
    eval_operand input_op st = SOME input_val ==>
    step_inst_base inst1 st = step_inst_base inst2 st
Proof
  rpt strip_tac >>
  asm_simp_tac branch_step_ss [step_inst_base_for ``JNZ``, eval_operand_def] >>
  Cases_on `input_val = 0w` >> gvs[bool_to_word_def]
QED

(* FRONT/APPEND helpers — eliminate PRE/LENGTH_FRONT arithmetic *)
Theorem LENGTH_FRONT_APPEND1[local]:
  !l (x:'a). l <> [] ==> LENGTH (FRONT l ++ [x]) = LENGTH l
Proof
  rw[LENGTH_APPEND, rich_listTheory.LENGTH_FRONT] >>
  Cases_on `l` >> fs[]
QED

Theorem EL_FRONT_APPEND1[local]:
  !l (x:'a) i. l <> [] /\ i < LENGTH l - 1 ==>
    EL i (FRONT l ++ [x]) = EL i l
Proof
  rw[] >> `i < LENGTH (FRONT l)` by (
    Cases_on `l` >> fs[rich_listTheory.LENGTH_FRONT]) >>
  simp[EL_APPEND1] >>
  irule rich_listTheory.EL_FRONT >> fs[NULL_EQ]
QED

Theorem EL_LAST_FRONT_APPEND1[local]:
  !l (x:'a). l <> [] ==> EL (LENGTH l - 1) (FRONT l ++ [x]) = x
Proof
  rw[] >> `LENGTH l >= 1` by (Cases_on `l` >> fs[]) >>
  simp[rich_listTheory.LENGTH_FRONT, EL_APPEND2] >>
  `LENGTH l - (PRE (LENGTH l) + 1) = 0` by DECIDE_TAC >> simp[]
QED

Theorem EL_FRONT_APPEND2[local]:
  !l (x:'a) y i. l <> [] /\ i < LENGTH l - 1 ==>
    EL i (FRONT l ++ [x; y]) = EL i l
Proof
  rw[] >> `i < LENGTH (FRONT l)` by (
    Cases_on `l` >> fs[rich_listTheory.LENGTH_FRONT]) >>
  simp[EL_APPEND1] >>
  irule rich_listTheory.EL_FRONT >> fs[NULL_EQ]
QED

(* Core of ISZERO insertion: at the last instruction position, the original
   block runs JNZ(v, fst, snd) while the transformed runs ISZERO(v→tmp) then
   JNZ(tmp, snd, fst). Both reach the same branch target; the transformed
   state has an extra variable tmp. *)
Theorem jnz_iszero_insertion_core[local]:
  !bb bb' iz new_term fuel ctx st tmp id v fst_lbl snd_lbl N.
    N = LENGTH bb.bb_instructions /\ N >= 1 /\
    st.vs_inst_idx = N - 1 /\
    EL (N - 1) bb.bb_instructions = LAST bb.bb_instructions /\
    (LAST bb.bb_instructions).inst_opcode = JNZ /\
    (LAST bb.bb_instructions).inst_operands =
      [Var v; Label fst_lbl; Label snd_lbl] /\
    iz = <| inst_id := id;
            inst_opcode := ISZERO;
            inst_operands := [Var v]; inst_outputs := [tmp] |> /\
    new_term = (LAST bb.bb_instructions) with inst_operands :=
      [Var tmp; Label snd_lbl; Label fst_lbl] /\
    bb'.bb_instructions = FRONT bb.bb_instructions ++ [iz; new_term] /\
    LENGTH bb'.bb_instructions = N + 1
  ==>
    lift_result (state_equiv {tmp}) (execution_equiv {tmp}) (execution_equiv {tmp})
      (exec_block fuel ctx bb st) (exec_block fuel ctx bb' st)

Proof
  rpt strip_tac >>
  sg `bb.bb_instructions <> []`
    >- (Cases_on `bb.bb_instructions` >> fs[]) >>
  (* Unroll both run_blocks once *)
  ONCE_REWRITE_TAC[exec_block_def] >>
  (* gvs substitutes EL(N-1) = LAST into goal, enabling step_inst resolution *)
  gvs[venomInstTheory.get_instruction_def, step_inst_non_invoke,
      venomInstTheory.is_terminator_def, EL_APPEND1, EL_APPEND2,
      listTheory.LENGTH_FRONT] >>
  (* Resolve only JNZ/ISZERO and operand shapes, then case split on v. *)
  asm_simp_tac branch_step_ss
    [step_inst_base_for ``JNZ``, step_inst_base_for ``ISZERO``,
     exec_pure1_def, eval_operand_def, lookup_var_def] >>
  Cases_on `FLOOKUP st.vs_vars v` >>
  simp[lift_result_def, update_var_def] >>
  (* SOME case: simplify original's case expression *)
  rename1 `FLOOKUP st.vs_vars v = SOME val` >>
  Cases_on `val = 0w` >> simp[jump_to_def] >>
  (* Unroll transformed exec_block for the JNZ step.  Keep the two value
     branches separate so simplification does not traverse both large goals. *)
  ONCE_REWRITE_TAC[exec_block_def]
  >- (gvs[venomInstTheory.get_instruction_def, step_inst_non_invoke,
          venomInstTheory.is_terminator_def, EL_APPEND2,
          listTheory.LENGTH_FRONT, step_inst_base_for ``JNZ``, eval_operand_def,
          lookup_var_def, FLOOKUP_UPDATE, bool_to_word_def, jump_to_def] >>
      IF_CASES_TAC >>
      simp[lift_result_def, state_equiv_def, execution_equiv_def,
           lookup_var_def, FLOOKUP_UPDATE])
  >- (gvs[venomInstTheory.get_instruction_def, step_inst_non_invoke,
          venomInstTheory.is_terminator_def, EL_APPEND2,
          listTheory.LENGTH_FRONT, step_inst_base_for ``JNZ``, eval_operand_def,
          lookup_var_def, FLOOKUP_UPDATE, bool_to_word_def, jump_to_def] >>
      IF_CASES_TAC >>
      simp[lift_result_def, state_equiv_def, execution_equiv_def,
           lookup_var_def, FLOOKUP_UPDATE])
QED

(* Helper: dfg_get_def returns instructions that are inst_wf *)
Theorem dfg_inst_wf[local]:
  !fn v inst.
    fn_inst_wf fn /\
    dfg_get_def (dfg_build_function fn) v = SOME inst ==>
    inst_wf inst
Proof
  rpt strip_tac >>
  drule dfg_build_function_correct >> strip_tac >>
  fs[fn_inst_wf_def, venomInstTheory.fn_insts_def] >>
  drule mem_fn_insts_blocks_rev >> strip_tac >>
  metis_tac[]
QED

(* Helper: monotonicity of lift_result for state_equiv/execution_equiv *)
Theorem lift_result_subset[local]:
  !vars1 vars2 r1 r2.
    vars1 SUBSET vars2 /\
    lift_result (state_equiv vars1) (execution_equiv vars1) (execution_equiv vars1) r1 r2 ==>
    lift_result (state_equiv vars2) (execution_equiv vars2) (execution_equiv vars2) r1 r2
Proof
  rpt strip_tac >>
  irule (REWRITE_RULE [AND_IMP_INTRO] lift_result_mono) >>
  qexistsl_tac [`state_equiv vars1`, `execution_equiv vars1`] >>
  simp[] >> metis_tac[state_equiv_subset, execution_equiv_subset]
QED

(* Well-formed ISZERO instructions have exactly one operand. *)
Theorem iszero_operand_singleton[local]:
  !x. inst_wf x /\ x.inst_opcode = ISZERO ==>
    ?op. x.inst_operands = [op]
Proof
  rpt strip_tac >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute]
QED


(* ===== Cross-State Per-Block Simulation (reversed triangle) ===== *)

(* Leg 1: Running the ORIGINAL block on two state_equiv states gives
   lift_result-related results (because original operands are not fresh).
   Leg 2: Running original vs transformed on the SAME state s2 gives
   lift_result-related results (bo_block_sim).
   Compose via lift_result_trans. *)

(* ===== run_block bridge ===== *)

Theorem exec_block_agree_prefix_from_idx[local]:
  !(R_ok : venom_state -> venom_state -> bool)
   (R_term : venom_state -> venom_state -> bool)
   bb bb' fuel ctx s (P : venom_state -> bool).
    (!s. R_ok s s) /\ (!s. R_term s s) /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    ~NULL bb.bb_instructions /\
    P s /\
    LENGTH bb'.bb_instructions >= LENGTH bb.bb_instructions /\
    (!i. i < LENGTH bb.bb_instructions - 1 ==>
      EL i bb'.bb_instructions = EL i bb.bb_instructions) /\
    (!st st' inst. P st /\
       st.vs_inst_idx < LENGTH bb.bb_instructions - 1 /\
       EL st.vs_inst_idx bb.bb_instructions = inst /\
       ~is_terminator inst.inst_opcode /\
       step_inst fuel ctx inst st = OK st' ==>
       P (st' with vs_inst_idx := SUC st.vs_inst_idx)) /\
    (!st. P st /\
          st.vs_inst_idx = LENGTH bb.bb_instructions - 1 /\
          st.vs_inst_idx < LENGTH bb'.bb_instructions ==>
      lift_result R_ok R_term R_term
        (exec_block fuel ctx bb st)
        (exec_block fuel ctx bb' st)) ==>
    lift_result R_ok R_term R_term
      (exec_block fuel ctx bb s)
      (exec_block fuel ctx bb' s)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `N = LENGTH bb.bb_instructions` >>
  `N >= 1` by (Cases_on `bb.bb_instructions` >> fs[Abbr `N`, NULL_EQ]) >>
  `!n st.
     n = N - st.vs_inst_idx /\
     st.vs_inst_idx < N /\
     P st ==>
     lift_result R_ok R_term R_term
       (exec_block fuel ctx bb st)
       (exec_block fuel ctx bb' st)`
    suffices_by (
      disch_then (qspecl_then [`N - s.vs_inst_idx`, `s`] mp_tac) >>
      simp[Abbr `N`]) >>
  completeInduct_on `n` >> rw[] >>
  qabbrev_tac `idx = st.vs_inst_idx` >>
  Cases_on `idx < N - 1`
  >- (
    `EL idx bb'.bb_instructions = EL idx bb.bb_instructions` by (
      qpat_x_assum `!i. i < _ - 1 ==> _` (qspec_then `idx` mp_tac) >>
      simp[Abbr `idx`]) >>
    `idx < LENGTH bb'.bb_instructions` by simp[Abbr `idx`] >>
    ONCE_REWRITE_TAC[exec_block_def] >>
    simp[venomInstTheory.get_instruction_def] >>
    Cases_on `step_inst fuel ctx (EL idx bb.bb_instructions) st` >>
    simp[lift_result_refl] >>
    Cases_on `is_terminator (EL idx bb.bb_instructions).inst_opcode` >>
    simp[lift_result_refl] >>
    `P (v with vs_inst_idx := SUC idx)` by (
      qpat_x_assum `!st st' inst. _` (qspecl_then [`st`, `v`, `EL idx bb.bb_instructions`] mp_tac) >>
      simp[Abbr `idx`]) >>
    qpat_x_assum `!m. m < _ ==> _` (qspec_then `N - SUC idx` mp_tac) >>
    (impl_tac >- simp[Abbr `idx`]) >>
    disch_then (qspec_then `v with vs_inst_idx := SUC idx` mp_tac) >>
    simp[Abbr `idx`]) >>
  `idx = N - 1` by simp[Abbr `idx`] >>
  `idx < LENGTH bb'.bb_instructions` by simp[Abbr `idx`] >>
  first_x_assum (qspec_then `st` mp_tac) >>
  simp[Abbr `idx`, Abbr `N`]
QED

Theorem exec_block_agree_prefix_noP_from_idx[local]:
  !(R_ok : venom_state -> venom_state -> bool)
   (R_term : venom_state -> venom_state -> bool)
   bb bb' fuel ctx s.
    (!s. R_ok s s) /\ (!s. R_term s s) /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    ~NULL bb.bb_instructions /\
    LENGTH bb'.bb_instructions >= LENGTH bb.bb_instructions /\
    (!i. i < LENGTH bb.bb_instructions - 1 ==>
      EL i bb'.bb_instructions = EL i bb.bb_instructions) /\
    (!st. st.vs_inst_idx = LENGTH bb.bb_instructions - 1 /\
          st.vs_inst_idx < LENGTH bb'.bb_instructions ==>
      lift_result R_ok R_term R_term
        (exec_block fuel ctx bb st)
        (exec_block fuel ctx bb' st)) ==>
    lift_result R_ok R_term R_term
      (exec_block fuel ctx bb s)
      (exec_block fuel ctx bb' s)
Proof
  rpt strip_tac >>
  qspecl_then [`R_ok`, `R_term`, `bb`, `bb'`, `fuel`, `ctx`, `s`, `\s. T`]
    mp_tac exec_block_agree_prefix_from_idx >>
  simp[]
QED

Theorem exec_block_replace_last_from_idx[local]:
  !(R_ok : venom_state -> venom_state -> bool)
   (R_term : venom_state -> venom_state -> bool)
   bb new_last fuel ctx s (P : venom_state -> bool).
    (!s. R_ok s s) /\ (!s. R_term s s) /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    ~NULL bb.bb_instructions /\
    P s /\
    is_terminator (LAST bb.bb_instructions).inst_opcode /\
    (LAST bb.bb_instructions).inst_opcode <> INVOKE /\
    is_terminator new_last.inst_opcode /\
    new_last.inst_opcode <> INVOKE /\
    (!st st' inst. P st /\
       st.vs_inst_idx < LENGTH bb.bb_instructions - 1 /\
       EL st.vs_inst_idx bb.bb_instructions = inst /\
       ~is_terminator inst.inst_opcode /\
       step_inst fuel ctx inst st = OK st' ==>
       P (st' with vs_inst_idx := SUC st.vs_inst_idx)) /\
    (!st. P st /\
          st.vs_inst_idx = LENGTH bb.bb_instructions - 1 ==>
      step_inst_base (LAST bb.bb_instructions) st =
      step_inst_base new_last st) ==>
    lift_result R_ok R_term R_term
      (exec_block fuel ctx bb s)
      (exec_block fuel ctx
        (bb with bb_instructions := FRONT bb.bb_instructions ++ [new_last]) s)
Proof
  rpt gen_tac >> strip_tac >>
  `bb.bb_instructions <> []` by fs[NULL_EQ] >>
  qabbrev_tac `bb' = bb with bb_instructions :=
    FRONT bb.bb_instructions ++ [new_last]` >>
  qabbrev_tac `N = LENGTH bb.bb_instructions` >>
  `N >= 1` by (Cases_on `bb.bb_instructions` >> fs[Abbr `N`]) >>
  `LENGTH bb'.bb_instructions = LENGTH bb.bb_instructions` by
    simp[Abbr `bb'`, LENGTH_FRONT_APPEND1] >>
  `!n st. n = N - st.vs_inst_idx /\ st.vs_inst_idx < N /\ P st ==>
     lift_result R_ok R_term R_term
       (exec_block fuel ctx bb st) (exec_block fuel ctx bb' st)`
    suffices_by (
      disch_then (qspecl_then [`N - s.vs_inst_idx`, `s`] mp_tac) >> simp[]) >>
  completeInduct_on `n` >> rw[] >>
  Cases_on `st.vs_inst_idx < N - 1`
  >- (
    `EL st.vs_inst_idx bb'.bb_instructions =
     EL st.vs_inst_idx bb.bb_instructions` by
      simp[Abbr `bb'`, EL_FRONT_APPEND1] >>
    ONCE_REWRITE_TAC[exec_block_def] >>
    simp[venomInstTheory.get_instruction_def] >>
    Cases_on `step_inst fuel ctx (EL st.vs_inst_idx bb.bb_instructions) st` >>
    simp[lift_result_refl] >>
    Cases_on `is_terminator (EL st.vs_inst_idx bb.bb_instructions).inst_opcode` >>
    simp[lift_result_refl] >>
    qpat_x_assum `!m. m < _ ==> _` (qspec_then `N - SUC st.vs_inst_idx` mp_tac) >>
    (impl_tac >- simp[]) >>
    disch_then (qspec_then `v with vs_inst_idx := SUC st.vs_inst_idx` mp_tac) >>
    simp[] >> disch_then irule >>
    metis_tac[]) >>
  `st.vs_inst_idx = N - 1` by simp[] >>
  `EL st.vs_inst_idx bb.bb_instructions = LAST bb.bb_instructions` by
    simp[LAST_EL, PRE_SUB1] >>
  `EL st.vs_inst_idx bb'.bb_instructions = new_last` by
    simp[Abbr `bb'`, Abbr `N`, EL_LAST_FRONT_APPEND1] >>
  ONCE_REWRITE_TAC[exec_block_def] >>
  simp[venomInstTheory.get_instruction_def, step_inst_non_invoke] >>
  (`step_inst_base (LAST bb.bb_instructions) st =
   step_inst_base new_last st` by metis_tac[]) >>
  Cases_on `step_inst_base new_last st` >>
  simp[lift_result_refl]
QED

Theorem bo_block_sim_iszero_removal_from_idx[local]:
  !fn vars bb fuel ctx s v fst_lbl snd_lbl prev_inst new_cond.
    wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    ~NULL bb.bb_instructions /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    bo_related_boundary fn vars s /\
    (LAST bb.bb_instructions).inst_opcode = JNZ /\
    (LAST bb.bb_instructions).inst_operands =
      [Var v; Label fst_lbl; Label snd_lbl] /\
    dfg_get_def (dfg_build_function fn) v = SOME prev_inst /\
    prev_inst.inst_opcode = ISZERO /\
    prev_inst.inst_operands = [new_cond] /\
    (!bb inst x. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
       MEM (Var x) inst.inst_operands ==> x NOTIN vars) ==>
    lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
      (exec_block fuel ctx bb s)
      (exec_block fuel ctx
        (bb with bb_instructions := FRONT bb.bb_instructions ++
          [(LAST bb.bb_instructions) with inst_operands :=
            [new_cond; Label snd_lbl; Label fst_lbl]]) s)
Proof
  rpt strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `MEM (LAST bb.bb_instructions) bb.bb_instructions` by fs[rich_listTheory.MEM_LAST_NOT_NIL, NULL_EQ] >>
  `v NOTIN vars` by metis_tac[MEM] >>
  `MEM prev_inst (fn_insts fn)` by metis_tac[dfg_build_function_correct] >>
  `!x. new_cond = Var x ==> x NOTIN vars`
    by metis_tac[fn_insts_mem_block, MEM] >>
  irule exec_block_replace_last_from_idx >>
  simp[venomInstTheory.is_terminator_def, state_equiv_refl, execution_equiv_refl] >>
  qexists_tac `\st. lookup_block st.vs_current_bb fn.fn_blocks = SOME bb /\
                     bo_related_boundary fn vars st` >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      `st.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
      `MEM (EL st.vs_inst_idx bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
      `st'.vs_current_bb = st.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      simp[] >> metis_tac[bo_related_boundary_step]) >>
  rpt strip_tac >>
  `LENGTH bb.bb_instructions <> 0` by fs[NULL_EQ] >>
  `st.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  `EL st.vs_inst_idx bb.bb_instructions = LAST bb.bb_instructions`
    by fs[LAST_EL, PRE_SUB1, NULL_EQ] >>
  `?input_val. eval_operand new_cond st = SOME input_val /\
               lookup_var v st = SOME (bool_to_word (input_val = 0w))` by
    (irule bo_related_boundary_jnz >>
     qexistsl_tac [`bb`, `fn`, `prev_inst`, `LAST bb.bb_instructions`] >>
     simp[] >> qexists_tac `vars` >> simp[]) >>
  irule jnz_iszero_equiv >> simp[] >> metis_tac[]
QED

Theorem bo_block_sim_iszero_insertion_from_idx[local]:
  !bb fuel ctx s v fst_lbl snd_lbl tmp id.
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    ~NULL bb.bb_instructions /\
    (LAST bb.bb_instructions).inst_opcode = JNZ /\
    (LAST bb.bb_instructions).inst_operands = [Var v; Label fst_lbl; Label snd_lbl] ==>
    lift_result (state_equiv {tmp}) (execution_equiv {tmp}) (execution_equiv {tmp})
      (exec_block fuel ctx bb s)
      (exec_block fuel ctx
        (bb with bb_instructions := FRONT bb.bb_instructions ++
          [<| inst_id := id; inst_opcode := ISZERO;
              inst_operands := [Var v]; inst_outputs := [tmp] |>;
           (LAST bb.bb_instructions) with inst_operands :=
             [Var tmp; Label snd_lbl; Label fst_lbl]]) s)
Proof
  rpt gen_tac >> strip_tac >> simp[] >>
  qabbrev_tac `iz = <| inst_id := id; inst_opcode := ISZERO;
                        inst_operands := [Var v]; inst_outputs := [tmp] |>` >>
  qabbrev_tac `new_term = (LAST bb.bb_instructions) with inst_operands :=
    [Var tmp; Label snd_lbl; Label fst_lbl]` >>
  qabbrev_tac `bb' = bb with bb_instructions :=
    FRONT bb.bb_instructions ++ [iz; new_term]` >>
  sg `bb.bb_instructions <> []` >- fs[NULL_EQ] >>
  qabbrev_tac `N = LENGTH bb.bb_instructions` >>
  sg `N >= 1` >- (Cases_on `bb.bb_instructions` >> fs[Abbr `N`]) >>
  sg `LENGTH (FRONT bb.bb_instructions) = N - 1`
    >- simp[listTheory.LENGTH_FRONT, Abbr `N`] >>
  sg `bb'.bb_instructions = FRONT bb.bb_instructions ++ [iz; new_term]`
    >- simp[Abbr `bb'`] >>
  sg `LENGTH bb'.bb_instructions = N + 1` >- simp[] >>
  irule exec_block_agree_prefix_noP_from_idx >>
  simp[state_equiv_refl, execution_equiv_refl] >>
  conj_tac >- (rpt strip_tac >> simp[EL_APPEND1] >>
    irule rich_listTheory.EL_FRONT >> simp[NULL_EQ]) >>
  rpt strip_tac >>
  irule jnz_iszero_insertion_core >>
  simp[LAST_EL, PRE_SUB1, Abbr `N`, Abbr `new_term`, Abbr `iz`]
QED

Theorem phi_prefix_length_front_append1_non_phi[local]:
  !l x. l <> [] /\ (LAST l).inst_opcode <> PHI /\ x.inst_opcode <> PHI ==>
    phi_prefix_length (FRONT l ++ [x]) = phi_prefix_length l
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `l` >> gvs[phi_prefix_length_def] >>
  Cases_on `h.inst_opcode = PHI` >> gvs[phi_prefix_length_def]
QED

Theorem phi_prefix_length_front_append2_non_phi[local]:
  !l x y. l <> [] /\ (LAST l).inst_opcode <> PHI /\ x.inst_opcode <> PHI ==>
    phi_prefix_length (FRONT l ++ [x; y]) = phi_prefix_length l
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `l` >> gvs[phi_prefix_length_def] >>
  Cases_on `h.inst_opcode = PHI` >> gvs[phi_prefix_length_def]
QED

Definition bo_block_rewrite_def:
  bo_block_rewrite fn vars bb bb' <=>
    bb' = bb \/
    (~NULL bb.bb_instructions /\
     (LAST bb.bb_instructions).inst_opcode = JNZ /\
     ?v yes no.
       (LAST bb.bb_instructions).inst_operands = [Var v; Label yes; Label no] /\
       ((?prev.
          dfg_get_def (dfg_build_function fn) v = SOME prev /\
          prev.inst_opcode = ISZERO /\
          bb' = bb with bb_instructions :=
            FRONT bb.bb_instructions ++
            [(LAST bb.bb_instructions) with inst_operands :=
              [HD prev.inst_operands; Label no; Label yes]]) \/
        (?tmp id.
          tmp IN vars /\
          bb' = bb with bb_instructions :=
            FRONT bb.bb_instructions ++
            [<|inst_id := id; inst_opcode := ISZERO;
               inst_operands := [Var v]; inst_outputs := [tmp]|>;
             (LAST bb.bb_instructions) with inst_operands :=
               [Var tmp; Label no; Label yes]])))
End

Theorem bo_block_rewrite_mono:
  vars SUBSET more /\ bo_block_rewrite fn vars bb bb' ==>
  bo_block_rewrite fn more bb bb'
Proof
  rw[bo_block_rewrite_def] >> gvs[SUBSET_DEF] >> metis_tac[]
QED

Theorem bo_block_rewrite_label[local]:
  bo_block_rewrite fn vars bb bb' ==> bb'.bb_label = bb.bb_label
Proof
  rw[bo_block_rewrite_def] >> gvs[]
QED

Theorem bo_rewrite_phi_prefix[local]:
  bo_block_rewrite fn vars bb bb' ==>
  phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions /\
  (!i. i < phi_prefix_length bb.bb_instructions ==>
    EL i bb'.bb_instructions = EL i bb.bb_instructions)
Proof
  rw[bo_block_rewrite_def] >> gvs[NULL_EQ] >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by
    (irule phi_prefix_length_lt_last_non_phi >> simp[]) >>
  simp[phi_prefix_length_front_append1_non_phi,
       phi_prefix_length_front_append2_non_phi, EL_FRONT_APPEND1, EL_FRONT_APPEND2]
QED

Theorem bo_block_sim_from_phi_idx[local]:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bo_related_boundary fn vars s /\
  s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
  bo_block_rewrite fn vars bb bb' /\
  (!bb inst x. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
    MEM (Var x) inst.inst_operands ==> x NOTIN vars) ==>
  lift_result (state_equiv vars) (execution_equiv vars) (execution_equiv vars)
    (exec_block fuel ctx bb s) (exec_block fuel ctx bb' s)
Proof
  rw[bo_block_rewrite_def] >> gvs[lift_result_refl, state_equiv_refl, execution_equiv_refl] >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by
    (irule phi_prefix_length_lt_last_non_phi >> fs[NULL_EQ])
  >- (
    irule lift_result_subset >> qexists_tac `{}` >> simp[EMPTY_SUBSET] >>
    `inst_wf prev` by (drule_all dfg_inst_wf >> simp[]) >>
    `?op. prev.inst_operands = [op]` by metis_tac[iszero_operand_singleton] >>
    gvs[] >> irule bo_block_sim_iszero_removal_from_idx >> simp[] >>
    qexistsl_tac [`fn`, `prev`, `vars`] >> simp[] >> metis_tac[]) >>
  irule lift_result_subset >> qexists_tac `{tmp}` >> simp[SUBSET_DEF] >>
  metis_tac[bo_block_sim_iszero_insertion_from_idx]
QED

Theorem bo_same_block_run_block_equiv[local]:
  !fn vars bb fuel ctx s1 s2.
    state_equiv vars s1 s2 /\
    MEM bb fn.fn_blocks /\
    (!bb inst x. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
       MEM (Var x) inst.inst_operands ==> x NOTIN vars) ==>
    lift_result (state_equiv vars)
               (execution_equiv vars)
               (execution_equiv vars)
      (run_block fuel ctx bb s1)
      (run_block fuel ctx bb s2)
Proof
  rpt strip_tac >>
  `EVERY (\inst. inst.inst_opcode = PHI ==>
              !x. MEM (Var x) inst.inst_operands ==> x NOTIN vars)
     bb.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  ONCE_REWRITE_TAC[run_block_def] >>
  DISJ_CASES_TAC (Q.SPECL [`s1`, `bb.bb_instructions`] eval_phis_ok_or_error_defs)
  >- (
    qpat_x_assum `?s'. eval_phis s1 bb.bb_instructions = OK s'`
      (qx_choose_then `s1_phi` strip_assume_tac) >>
    `?s2_phi. eval_phis s2 bb.bb_instructions = OK s2_phi /\
              state_equiv vars s1_phi s2_phi` by
      (qspecl_then [`s1`, `s2`, `vars`, `bb.bb_instructions`, `s1_phi`]
         mp_tac eval_phis_state_equiv >> simp[]) >>
    simp[] >>
    qspecl_then [`state_equiv vars`, `execution_equiv vars`, `fn`]
      mp_tac (cj 1 exec_block_preserves_R) >>
    simp[state_equiv_execution_equiv_valid_state_rel] >>
    impl_tac
    >- (rpt conj_tac
        >- metis_tac[state_equiv_trans]
        >- metis_tac[execution_equiv_trans]
        >- (rpt strip_tac >> res_tac >>
            fs[state_equiv_def, execution_equiv_def])) >>
    disch_then (qspecl_then [`fuel`, `ctx`, `bb`,
      `s1_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions`,
      `s2_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions`] mp_tac) >>
    simp[] >>
    impl_tac >- (irule state_equiv_inst_idx >> simp[]) >>
    simp[]) >>
  qpat_x_assum `?e. eval_phis s1 bb.bb_instructions = Error e` strip_assume_tac >>
  DISJ_CASES_TAC (Q.SPECL [`s2`, `bb.bb_instructions`] eval_phis_ok_or_error_defs)
  >- (
    first_x_assum (qx_choose_then `s2_phi` strip_assume_tac) >>
    simp[lift_result_def] >>
    qspecl_then [`s2`, `s1`, `vars`, `bb.bb_instructions`, `s2_phi`]
      mp_tac eval_phis_state_equiv >>
    impl_tac >- (rpt conj_tac >> TRY (simp[]) >> metis_tac[state_equiv_sym]) >>
    strip_tac >> gvs[])
  >- (
    first_x_assum (qx_choose_then `e2` strip_assume_tac) >>
    simp[lift_result_def])
QED

Theorem bo_run_block_same_state_sim[local]:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bo_block_rewrite fn vars bb bb' /\
  bo_related_boundary fn vars s /\
  (!bb inst x. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
     MEM (Var x) inst.inst_operands ==> x NOTIN vars) ==>
  lift_result (state_equiv vars)
              (execution_equiv vars)
              (execution_equiv vars)
    (run_block fuel ctx bb s)
    (run_block fuel ctx bb' s)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  ONCE_REWRITE_TAC[venomExecSemanticsTheory.run_block_def] >>
  drule bo_rewrite_phi_prefix >> strip_tac >>
  `eval_phis s bb'.bb_instructions = eval_phis s bb.bb_instructions`
    by (irule eval_phis_same_phi_prefix >> simp[] >> metis_tac[]) >>
  simp[] >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >~ [`eval_phis s bb.bb_instructions = Error e`] >- simp[lift_result_def] >>
  rename1 `eval_phis s bb.bb_instructions = OK s_phi` >> simp[] >>
  `s_phi.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  `EVERY (\inst. inst.inst_opcode = PHI ==>
      !x. MEM (Var x) inst.inst_operands ==> x NOTIN vars) bb.bb_instructions`
    by (simp[EVERY_MEM] >> metis_tac[]) >>
  drule_all bo_related_boundary_phis >> strip_tac >>
  irule bo_block_sim_from_phi_idx >> simp[] >>
  metis_tac[]
QED

Theorem bo_run_block_cross_sim[local]:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
  state_equiv vars s1 s2 /\ boundary_state fn (bo_iszero_fact fn) s1 /\
  bo_block_rewrite fn vars bb bb' /\
  (!bb inst x. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
     MEM (Var x) inst.inst_operands ==> x NOTIN vars) ==>
  lift_result (state_equiv vars)
              (execution_equiv vars)
              (execution_equiv vars)
    (run_block fuel ctx bb s1)
    (run_block fuel ctx bb' s2)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `lookup_block s2.vs_current_bb fn.fn_blocks = SOME bb` by fs[state_equiv_def] >>
  `bo_related_boundary fn vars s2` by metis_tac[bo_related_boundary_def, state_equiv_sym] >>
  qspecl_then [`state_equiv vars`,
               `execution_equiv vars`]
    mp_tac lift_result_trans >>
  impl_tac >- metis_tac[state_equiv_trans, execution_equiv_trans] >>
  disch_then irule >> qexists_tac `run_block fuel ctx bb s2` >>
  conj_tac
  >- (irule bo_same_block_run_block_equiv >> simp[] >> metis_tac[]) >>
  metis_tac[bo_run_block_same_state_sim]
QED

Theorem bo_function_rewrite_correct:
  !fuel ctx s1 s2.
    wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
    (!bb inst x. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
      MEM (Var x) inst.inst_operands ==> x NOTIN vars) /\
    LIST_REL (bo_block_rewrite fn vars) fn.fn_blocks fn'.fn_blocks /\
    boundary_state fn (bo_iszero_fact fn) s1 /\ state_equiv vars s1 s2 ==>
    lift_result (state_equiv vars) (execution_equiv vars) (execution_equiv vars)
      (run_blocks fuel ctx fn s1) (run_blocks fuel ctx fn' s2)
Proof
  Induct_on `fuel` >> rpt strip_tac
  >- simp[run_blocks_def, lift_result_def] >>
  `s2.vs_current_bb = s1.vs_current_bb` by fs[state_equiv_def] >>
  ONCE_REWRITE_TAC[run_blocks_unfold] >> simp[] >>
  qspecl_then [`fn.fn_blocks`, `fn'.fn_blocks`, `bo_block_rewrite fn vars`,
               `s1.vs_current_bb`] mp_tac lookup_block_LIST_REL >>
  impl_tac >- metis_tac[bo_block_rewrite_label] >> strip_tac >>
  Cases_on `lookup_block s1.vs_current_bb fn.fn_blocks` >> gvs[lift_result_def] >>
  rename1 `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb` >>
  rename1 `bo_block_rewrite fn vars bb bb'` >> simp[] >>
  `lift_result (state_equiv vars) (execution_equiv vars) (execution_equiv vars)
       (run_block fuel ctx bb s1) (run_block fuel ctx bb' s2)`
    by (irule bo_run_block_cross_sim >> simp[] >> qexists_tac `fn` >> simp[] >> metis_tac[]) >>
  Cases_on `run_block fuel ctx bb s1` >>
  Cases_on `run_block fuel ctx bb' s2` >> gvs[lift_result_def] >>
  rename1 `run_block fuel ctx bb s1 = OK t1` >>
  rename1 `state_equiv _ t1 t2` >>
  `t1.vs_halted = t2.vs_halted` by metis_tac[state_equiv_halted] >>
  Cases_on `t2.vs_halted` >> simp[lift_result_def]
  >- fs[state_equiv_def] >>
  `boundary_state fn (bo_iszero_fact fn) t1`
    by metis_tac[boundary_state_block, bo_iszero_local_fact] >>
  first_x_assum (qspecl_then [`ctx`, `t1`, `t2`] irule) >>
  metis_tac[]
QED
