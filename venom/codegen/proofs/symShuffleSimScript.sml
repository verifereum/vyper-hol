(*
 * The symbolic machine runs a planner prefix (stack shuffles, spills and
 * restores) without a SymBad, keeping the kinds of the frame's values.
 * Purely symbolic: no Venom state and no concrete assembly state.  The
 * concrete side comes from codegen's own prefix simulation and
 * asm_sym_steps_lockstep.
 *)
Theory symShuffleSim
Ancestors
  codegenSymRel mixedPrefixSim strongPrefixSim prefixExec prefixSim planExec
  contextCodegenRel asmSymSem asmSem stackPlanTypes list arithmetic o2UnitShapeDefs
  codegenSymO2Mode asmSymTableProps

Theorem sym_steps_at_from_canonical:
  sym_steps p env n ss = SymOK ss' ==>
  sym_steps_mode_at sh allow_own p env own n ss = SymOK ss'
Proof
  strip_tac >>
  drule_then (qspecl_then [`own`, `allow_own`] assume_tac) sym_steps_mode_ok >>
  Cases_on `sh` >> Cases_on `allow_own` >>
  fs[sym_steps_mode_at_def, sym_steps_mode_at_o2_lift]
QED

(* Successful symbolic runs compose without inspecting intermediate states. *)
Theorem sym_steps_pop:
  asm_block_at p ss.sym_base.as_pc [AsmOp "POP"] /\
  ss.sym_stack = v :: stk ==>
  sym_steps p env 1 ss =
    SymOK (ss with <| sym_base := asm_next ss.sym_base;
                     sym_stack := stk |>)
Proof
  strip_tac >> drule sym_steps_single >>
  simp[sym_step_def, sym_step_op_def, sym_set_stack_def]
QED

Theorem sym_steps_push_label:
  asm_block_at p ss.sym_base.as_pc [AsmPushLabel l] ==>
  sym_steps p env 1 ss =
    SymOK (ss with <| sym_base := asm_next ss.sym_base;
                     sym_stack := Lab l 0 :: ss.sym_stack |>)
Proof
  strip_tac >> drule sym_steps_single >>
  simp[sym_step_def, sym_set_stack_def]
QED

Theorem sym_steps_push:
  asm_block_at p ss.sym_base.as_pc [AsmPush bytes] ==>
  sym_steps p env 1 ss =
    SymOK (ss with <|
      sym_base := asm_next (ss.sym_base with as_stack := []);
      sym_stack := Val (word_of_bytes F (0w:bytes32) (REVERSE bytes)) ::
                   ss.sym_stack |>)
Proof
  strip_tac >> drule sym_steps_single >>
  simp[sym_step_def, asm_step_def, sym_lift_def, asm_next_def,
       sym_state_component_equality]
QED

Theorem sym_steps_label:
  asm_block_at p ss.sym_base.as_pc [AsmLabel l] ==>
  sym_steps p env 1 ss =
    SymOK (ss with <|
      sym_base := asm_next (ss.sym_base with as_stack := []) |>)
Proof
  strip_tac >> drule sym_steps_single >>
  simp[sym_step_def, asm_step_def, sym_lift_def, asm_next_def,
       sym_state_component_equality]
QED

Theorem sym_step_op_dup:
  ALOOKUP dup_table name = SOME n ==>
  sym_step_op p env name ss = sym_dup n ss
Proof
  strip_tac >> drule alistTheory.ALOOKUP_MEM >>
  simp[dup_table_def] >> strip_tac >> gvs[sym_step_op_def]
QED

Theorem sym_step_op_swap:
  ALOOKUP swap_table name = SOME n ==>
  sym_step_op p env name ss = sym_swap n ss
Proof
  strip_tac >> drule alistTheory.ALOOKUP_MEM >>
  simp[swap_table_def] >> strip_tac >>
  gvs[sym_step_op_def, dup_table_def]
QED

Theorem sym_steps_dup:
  asm_block_at p ss.sym_base.as_pc [AsmOp name] /\
  ALOOKUP dup_table name = SOME n /\ n < LENGTH ss.sym_stack ==>
  sym_steps p env 1 ss =
    SymOK (ss with <| sym_base := asm_next ss.sym_base;
                     sym_stack := EL n ss.sym_stack :: ss.sym_stack |>)
Proof
  strip_tac >> drule sym_step_op_dup >> strip_tac >>
  drule sym_steps_single >>
  simp[sym_step_def, sym_dup_def, sym_set_stack_def]
QED

Theorem sym_steps_swap:
  asm_block_at p ss.sym_base.as_pc [AsmOp name] /\
  ALOOKUP swap_table name = SOME n /\
  n < LENGTH ss.sym_stack /\ 0 < n ==>
  sym_steps p env 1 ss =
    SymOK (ss with <| sym_base := asm_next ss.sym_base;
      sym_stack := LUPDATE (HD ss.sym_stack) n
                     (LUPDATE (EL n ss.sym_stack) 0 ss.sym_stack) |>)
Proof
  strip_tac >> drule sym_step_op_swap >> strip_tac >>
  drule sym_steps_single >>
  simp[sym_step_def, sym_swap_def, sym_set_stack_def]
QED

Theorem sym_step_jumpdest:
  sym_step p env (AsmOp "JUMPDEST") ss =
    SymOK (ss with <|
      sym_base := asm_next (ss.sym_base with as_stack := []) |>)
Proof
  EVAL_TAC >> simp[sym_state_component_equality, asm_state_component_equality,
                   GSYM pred_setTheory.UNIV_DEF, finite_mapTheory.DRESTRICT_UNIV]
QED

Theorem sym_steps_jumpdest:
  asm_block_at p ss.sym_base.as_pc [AsmOp "JUMPDEST"] ==>
  sym_steps p env 1 ss =
    SymOK (ss with <|
      sym_base := asm_next (ss.sym_base with as_stack := []) |>)
Proof
  strip_tac >> drule sym_steps_single >> simp[sym_step_jumpdest]
QED

(* The successor boundary needs only the tail run, not its derivation. *)
Theorem sym_steps_pops_suc:
  asm_block_at p ss.sym_base.as_pc (REPLICATE (SUC k) (AsmOp "POP")) /\
  ss.sym_stack = v :: stk /\
  sym_steps p env k
    (ss with <| sym_base := asm_next ss.sym_base; sym_stack := stk |>) =
    SymOK (ss with <|
      sym_base := ss.sym_base with as_pc := ss.sym_base.as_pc + SUC k;
      sym_stack := DROP k stk |>) ==>
  sym_steps p env (SUC k) ss =
    SymOK (ss with <|
      sym_base := ss.sym_base with as_pc := ss.sym_base.as_pc + SUC k;
      sym_stack := DROP (SUC k) ss.sym_stack |>)
Proof
  strip_tac >>
  `asm_block_at p ss.sym_base.as_pc [AsmOp "POP"]` by
    gvs[rich_listTheory.REPLICATE, stackOpSimTheory.asm_block_at_cons] >>
  drule_all sym_steps_pop >> strip_tac >>
  rewrite_tac[SUC_ONE_ADD] >> irule sym_steps_compose >>
  qexists_tac `ss with <| sym_base := asm_next ss.sym_base; sym_stack := stk |>` >>
  simp[SUC_ONE_ADD]
QED

Theorem sym_steps_pops:
  !k ss.
    asm_block_at p ss.sym_base.as_pc (REPLICATE k (AsmOp "POP")) /\
    k <= LENGTH ss.sym_stack ==>
    sym_steps p env k ss =
      SymOK (ss with <|
        sym_base := ss.sym_base with as_pc := ss.sym_base.as_pc + k;
        sym_stack := DROP k ss.sym_stack |>)
Proof
  Induct >- simp[asmSpliceTheory.sym_steps_def,
                 sym_state_component_equality] >>
  rpt strip_tac >> namedCases_on `ss.sym_stack` ["", "v stk"]
  >- gvs[] >>
  qpat_assum `ss.sym_stack = _` (fn th => SUBST1_TAC (GSYM th)) >>
  irule sym_steps_pops_suc >>
  gvs[asm_next_def, sym_state_component_equality, SUC_ONE_ADD,
      rich_listTheory.REPLICATE, stackOpSimTheory.asm_block_at_cons]
QED

Theorem mem_labels_frame_domain:
  (!b. ~P b ==> FLOOKUP labs' b = FLOOKUP labs b) /\
  (!b. b IN FDOM labs ==> C b) /\
  (!b. P b ==> C b) ==>
  !b. b IN FDOM labs' ==> C b
Proof
  rpt strip_tac >> Cases_on `P b`
  >- metis_tac[] >>
  metis_tac[finite_mapTheory.FLOOKUP_DEF, optionTheory.NOT_SOME_NONE]
QED

Theorem sym_mstore_label_effect:
  ss.sym_stack = Val addr :: Lab l d :: stk ==>
  ?ss'. sym_mstore ss = SymOK ss' /\ ss'.sym_stack = stk /\
        ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
        ss'.sym_mem_labels =
          ss.sym_mem_labels |++ GENLIST (\i. (w2n addr+i, (l,d,i))) 32
Proof
  strip_tac >> simp[sym_mstore_def, asm_mstore_def, sym_lift_def,
                    asm_next_def, Excl "GENLIST"]
QED

Theorem sym_mstore_val_effect:
  ss.sym_stack = Val addr :: Val w :: stk ==>
  ?ss'. sym_mstore ss = SymOK ss' /\ ss'.sym_stack = stk /\
        ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
        ss'.sym_mem_labels =
          mem_labels_clear ss.sym_mem_labels (in_mem_range (w2n addr) 32)
Proof
  strip_tac >>
  simp[sym_mstore_def, sym_step_concrete_def, asm_op_arity_def,
       asm_op_arity_table_def, sval_val_def, asm_op_mem_reads_def,
       log_table_def, mem_labels_hit_def, asm_op_mem_writes_def,
       asmSemTheory.asm_step_op_def, asmSemTheory.asm_step_arith_def,
       asmSemTheory.asm_step_compare_def, asmSemTheory.asm_step_bitwise_def,
       asmSemTheory.asm_step_memory_def, asm_mstore_def, sym_lift_def,
       asm_next_def]
QED

Theorem sym_mload_label_effect:
  ss.sym_stack = Val addr :: stk /\
  mem_sval_at ss.sym_mem_labels (w2n addr) (Lab l d) ==>
  ?ss'. sym_mload ss = SymOK ss' /\
        ss'.sym_stack = Lab l d :: stk /\
        ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
        ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  simp[mem_sval_at_def] >> strip_tac >>
  simp[sym_mload_def, asm_next_def]
QED

Theorem sym_mload_val_effect:
  ss.sym_stack = Val addr :: stk /\
  mem_sval_at ss.sym_mem_labels (w2n addr) (Val w) ==>
  ?ss' w'. sym_mload ss = SymOK ss' /\
           ss'.sym_stack = Val w' :: stk /\
           ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
           ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  strip_tac >> drule mem_sval_val_no_label >> strip_tac >>
  simp[sym_mload_def, sym_step_concrete_def, asm_op_arity_def,
       asm_op_arity_table_def, sval_val_def, asm_op_mem_reads_def,
       asm_op_mem_writes_def, log_table_def,
       asmSemTheory.asm_step_op_def, asmSemTheory.asm_step_arith_def,
       asmSemTheory.asm_step_compare_def, asmSemTheory.asm_step_bitwise_def,
       asmSemTheory.asm_step_memory_def, asm_mload_def, sym_lift_def,
       asm_next_def, mem_labels_clear_def, GSYM pred_setTheory.UNIV_DEF,
       finite_mapTheory.DRESTRICT_UNIV]
QED

Theorem sym_mstore_label:
  ss.sym_stack = Val addr :: Lab l d :: stk ==>
  ?ss'. sym_mstore ss = SymOK ss' /\ ss'.sym_stack = stk /\
        ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
        mem_sval_at ss'.sym_mem_labels (w2n addr) (Lab l d) /\
        (!b. ~in_mem_range (w2n addr) 32 b ==>
             FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  strip_tac >> drule sym_mstore_label_effect >> strip_tac >>
  qexists_tac `ss'` >>
  pure_asm_rewrite_tac[mem_sval_at_store_label,
                       asmSymBridgeTheory.mstore_labels_lookup] >>
  simp[in_mem_range_def]
QED

Theorem sym_mstore_val:
  ss.sym_stack = Val addr :: Val w :: stk ==>
  ?ss'. sym_mstore ss = SymOK ss' /\ ss'.sym_stack = stk /\
        ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
        mem_sval_at ss'.sym_mem_labels (w2n addr) (Val w) /\
        (!b. ~in_mem_range (w2n addr) 32 b ==>
             FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  strip_tac >> drule sym_mstore_val_effect >> strip_tac >>
  qexists_tac `ss'` >> simp[mem_sval_at_clear, asmSymBridgeTheory.cleared_labels_lookup]
QED

Theorem sym_steps_mstore:
  asm_block_at p ss.sym_base.as_pc [AsmOp "MSTORE"] /\
  ss.sym_stack = Val addr :: sv :: stk ==>
  ?ss'. sym_steps p env 1 ss = SymOK ss' /\ ss'.sym_stack = stk /\
        ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
        mem_sval_at ss'.sym_mem_labels (w2n addr) sv /\
        (!b. ~in_mem_range (w2n addr) 32 b ==>
             FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  strip_tac >> drule sym_steps_single >>
  simp[sym_step_def, sym_step_op_def] >> strip_tac >>
  Cases_on `sv` >> metis_tac[sym_mstore_label, sym_mstore_val]
QED

Theorem op_kind_ok_val_retype_at:
  op_kind_ok_at sh fn ret op (Val w) ==> op_kind_ok_at sh fn ret op (Val w')
Proof
  Cases_on `op` >> Cases_on `sh` >> simp[op_kind_ok_at_def, op_kind_ok_def] >>
  rpt IF_CASES_TAC >> simp[]
QED

Theorem sym_steps_mload_kind_at:
  asm_block_at p ss.sym_base.as_pc [AsmOp "MLOAD"] /\
  ss.sym_stack = Val addr :: stk /\
  mem_sval_at ss.sym_mem_labels (w2n addr) sv /\
  op_kind_ok_at sh fn ret op sv ==>
  ?ss' sv'. sym_steps p env 1 ss = SymOK ss' /\
            ss'.sym_stack = sv' :: stk /\ op_kind_ok_at sh fn ret op sv' /\
            ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
            ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  strip_tac >> drule sym_steps_single >>
  simp[sym_step_def, sym_step_op_def] >> strip_tac >>
  Cases_on `sv`
  >- metis_tac[sym_mload_val_effect, op_kind_ok_val_retype_at] >>
  metis_tac[sym_mload_label_effect]
QED

Theorem sym_kinds_ok_push_with_base_at:
  !cp fn ret srest ps ss op sv base.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\ op_kind_ok_at sh fn ret op sv ==>
    sym_kinds_ok_at sh cp fn ret srest
      (ps with ps_stack := SNOC op ps.ps_stack)
      (ss with <|sym_base := base; sym_stack := sv :: ss.sym_stack|>)
Proof
  simp[sym_kinds_ok_at_def] >> rpt strip_tac >>
  qexists_tac `sv :: top` >> simp[]
QED

Theorem sym_prefix_push_lit_at:
  !cp fn ret srest ps ss initial_fmp lo p env v.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc (exec_stack_op initial_fmp (SOPush (Lit v))) ==>
    ?ss'. sym_steps p env 1 ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (apply_prefix_op initial_fmp lo (SOPush (Lit v)) ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  simp[exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def] >>
  rpt strip_tac >> drule sym_steps_push >>
  simp[asm_next_def] >> strip_tac >> irule sym_kinds_ok_push_with_base_at >>
  Cases_on `sh` >> simp[op_kind_ok_at_def, op_kind_ok_def]
QED

Theorem sym_prefix_push_label_at:
  !cp fn ret srest ps ss initial_fmp lo p env l.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc [AsmPushLabel l] ==>
    ?ss'. sym_steps p env 1 ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (ps with ps_stack := SNOC (Label l) ps.ps_stack) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  rpt strip_tac >> drule sym_steps_push_label >>
  simp[asm_next_def] >> strip_tac >> irule sym_kinds_ok_push_with_base_at >>
  Cases_on `sh` >> simp[op_kind_ok_at_def, op_kind_ok_def]
QED

Theorem sym_prefix_initial_fmp_at:
  !cp fn ret srest ps ss initial_fmp lo p env bound.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc (exec_stack_op initial_fmp (SOInitialFmp bound)) ==>
    ?ss'. sym_steps p env 1 ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (apply_prefix_op initial_fmp lo (SOInitialFmp bound) ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  simp[exec_stack_op_def, apply_prefix_op_def, stackModelTheory.stack_push_def] >>
  rpt strip_tac >> drule sym_steps_push >>
  simp[asm_next_def] >> strip_tac >> irule sym_kinds_ok_push_with_base_at >>
  Cases_on `sh` >> simp[op_kind_ok_at_def, op_kind_ok_def]
QED

Theorem sym_prefix_label_at:
  !cp fn ret srest ps ss initial_fmp lo p env l.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc (exec_stack_op initial_fmp (SOLabel l)) ==>
    ?ss'. sym_steps p env 1 ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (apply_prefix_op initial_fmp lo (SOLabel l) ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  simp[exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def] >>
  rpt strip_tac >> drule sym_steps_label >>
  gvs[asm_next_def, sym_kinds_ok_at_def]
QED

Theorem sym_kinds_ok_pop_at:
  !cp fn ret srest ps ss k base.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\ k <= LENGTH ps.ps_stack ==>
    sym_kinds_ok_at sh cp fn ret srest
      (ps with ps_stack := TAKE (LENGTH ps.ps_stack - k) ps.ps_stack)
      (ss with <|sym_base := base; sym_stack := DROP k ss.sym_stack|>)
Proof
  simp[sym_kinds_ok_at_def] >> rpt strip_tac >>
  qexists_tac `DROP k top` >>
  `REVERSE (TAKE (LENGTH ps.ps_stack - k) ps.ps_stack) =
   DROP k (REVERSE ps.ps_stack)` by
    metis_tac[rich_listTheory.BUTLASTN_TAKE_UNCOND, rich_listTheory.DROP_REVERSE] >>
  drule LIST_REL_LENGTH >> simp[] >> strip_tac >>
  simp[DROP_APPEND1, rich_listTheory.LIST_REL_DROP]
QED

Theorem sym_prefix_pop_at:
  !cp fn ret srest ps ss initial_fmp lo p env k.
    k <= LENGTH ps.ps_stack /\ sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc (exec_stack_op initial_fmp (SOPop k)) ==>
    ?ss'. sym_steps p env k ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (apply_prefix_op initial_fmp lo (SOPop k) ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + k /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  simp[exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def] >>
  rpt strip_tac >>
  `k <= LENGTH ss.sym_stack` by
    (gvs[sym_kinds_ok_at_def] >> drule LIST_REL_LENGTH >> simp[]) >>
  drule_all sym_steps_pops >> simp[] >> strip_tac >>
  irule sym_kinds_ok_pop_at >> simp[]
QED

Theorem sym_kinds_ok_peek_at:
  !cp fn ret srest ps ss k.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    0 < k /\ k <= LENGTH ps.ps_stack ==>
    op_kind_ok_at sh fn ret (EL (LENGTH ps.ps_stack - k) ps.ps_stack)
      (EL (k-1) ss.sym_stack)
Proof
  simp[sym_kinds_ok_at_def] >> rpt strip_tac >>
  `k - 1 < LENGTH top` by gvs[LIST_REL_EL_EQN] >>
  `EL (k-1) (REVERSE ps.ps_stack) =
   EL (LENGTH ps.ps_stack - k) ps.ps_stack` by
    (simp[EL_REVERSE] >> AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
  gvs[EL_APPEND_EQN, LIST_REL_EL_EQN] >>
  qpat_x_assum `!n. n < _ ==> op_kind_ok_at _ _ _ _ _`
    (qspec_then `k-1` mp_tac) >> simp[]
QED

Theorem sym_prefix_dup_at:
  !cp fn ret srest ps ss initial_fmp lo p env k.
    0 < k /\ k <= 16 /\ k <= LENGTH ps.ps_stack /\
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc (exec_stack_op initial_fmp (SODup k)) ==>
    ?ss'. sym_steps p env 1 ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (apply_prefix_op initial_fmp lo (SODup k) ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  simp[exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def] >>
  rpt strip_tac >>
  `k-1 < LENGTH ss.sym_stack` by
    (gvs[sym_kinds_ok_at_def] >> drule LIST_REL_LENGTH >> simp[]) >>
  `ALOOKUP dup_table (dup_name k) = SOME (k-1)` by
    (qspec_then `k-1` mp_tac stackOpSimTheory.dup_table_lookup >> simp[]) >>
  drule_all sym_steps_dup >> simp[asm_next_def] >> strip_tac >>
  irule sym_kinds_ok_push_with_base_at >> simp[] >> irule sym_kinds_ok_peek_at >>
  simp[] >> metis_tac[]
QED

Theorem sym_kinds_ok_swap_at:
  !cp fn ret srest ps ss k base.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\ 0 < k /\ k < LENGTH ps.ps_stack ==>
    sym_kinds_ok_at sh cp fn ret srest
      (ps with ps_stack := stack_swap k ps.ps_stack)
      (ss with <|sym_base := base;
        sym_stack := LUPDATE (HD ss.sym_stack) k
          (LUPDATE (EL k ss.sym_stack) 0 ss.sym_stack)|>)
Proof
  simp[sym_kinds_ok_at_def] >> rpt strip_tac >>
  drule LIST_REL_LENGTH >> simp[] >> strip_tac >>
  qexists_tac `LUPDATE (HD top) k (LUPDATE (EL k top) 0 top)` >>
  `0 < LENGTH top /\ k < LENGTH top` by simp[] >>
  `HD (top ++ srest) = HD top` by (Cases_on `top` >> gvs[]) >>
  `!i (l:operand list). 0 < i /\ i < LENGTH l ==>
     REVERSE (stack_swap i l) =
     LUPDATE (HD (REVERSE l)) i
       (LUPDATE (EL i (REVERSE l)) 0 (REVERSE l))` by
    (rpt strip_tac >>
     `stack_swap i l =
      stack_poke i (stack_peek 0 l) (stack_poke 0 (stack_peek i l) l)` by
       simp[stackModelTheory.stack_swap_def, stackModelTheory.stack_poke_def,
            stackModelTheory.stack_peek_def, LET_THM] >>
     `LENGTH (stack_poke 0 (stack_peek i l) l) = LENGTH l` by
       simp[stackModelTheory.stack_poke_def] >>
     simp[reorderSimTheory.reverse_stack_poke] >>
     `!j. j < LENGTH l ==> stack_peek j l = EL j (REVERSE l)` by
       (rpt strip_tac >> simp[stackModelTheory.stack_peek_def, EL_REVERSE] >>
        AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
     simp[EL]) >>
  pop_assum (qspecl_then [`k`, `ps.ps_stack`] mp_tac) >>
  impl_tac >- simp[] >> disch_then SUBST1_TAC >>
  simp[lupdate_append, EL_APPEND_EQN] >>
  gvs[asmSymBridgeTheory.LIST_REL_swap]
QED

Theorem sym_prefix_swap_at:
  !cp fn ret srest ps ss initial_fmp lo p env k.
    0 < k /\ k <= 16 /\ k < LENGTH ps.ps_stack /\
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc (exec_stack_op initial_fmp (SOSwap k)) ==>
    ?ss'. sym_steps p env 1 ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (apply_prefix_op initial_fmp lo (SOSwap k) ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + 1 /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  simp[exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def] >>
  rpt strip_tac >>
  `k < LENGTH ss.sym_stack` by
    (gvs[sym_kinds_ok_at_def] >> drule LIST_REL_LENGTH >> simp[]) >>
  `ALOOKUP swap_table (swap_name k) = SOME k` by
    (irule stackOpSimTheory.swap_table_lookup >> simp[]) >>
  drule_all sym_steps_swap >> simp[asm_next_def] >> strip_tac >>
  irule sym_kinds_ok_swap_at >> simp[]
QED

Theorem sym_prefix_push_var_at:
  !cp fn ret srest ps ss initial_fmp lo p env x.
    sym_kinds_ok_at sh cp fn ret srest ps ss ==>
    ?ss'. sym_steps p env (LENGTH (exec_stack_op initial_fmp (SOPush (Var x)))) ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (apply_prefix_op initial_fmp lo (SOPush (Var x)) ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + LENGTH (exec_stack_op initial_fmp (SOPush (Var x))) /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  simp[exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def,
       asmSpliceTheory.sym_steps_def]
QED

Theorem sym_prefix_poke_at:
  !cp fn ret srest ps ss initial_fmp lo p env n op.
    sym_kinds_ok_at sh cp fn ret srest ps ss ==>
    ?ss'. sym_steps p env (LENGTH (exec_stack_op initial_fmp (SOPoke n op))) ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (apply_prefix_op initial_fmp lo (SOPoke n op) ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + LENGTH (exec_stack_op initial_fmp (SOPoke n op)) /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  simp[exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def,
       asmSpliceTheory.sym_steps_def]
QED

Theorem sym_steps_push_offset:
  !p env ss off.
    off < dimword(:256) /\
    asm_block_at p ss.sym_base.as_pc [AsmPush (encode_num_bytes off)] ==>
    sym_steps p env 1 ss = SymOK (ss with <|
      sym_base := asm_next (ss.sym_base with as_stack := []);
      sym_stack := Val (n2w off) :: ss.sym_stack |>)
Proof
  rpt strip_tac >> drule sym_steps_push >>
  `w2n (n2w off : bytes32) = off` by simp[wordsTheory.w2n_n2w] >>
  qspec_then `n2w off : bytes32` mp_tac
    asmToBytecodeProofsTheory.word_of_bytes_encode_roundtrip >>
  simp[dividesTheory.divides_def]
QED

Theorem sym_steps_restore_kind_at:
  !p env ss off sv fn ret op.
    off < dimword(:256) /\
    asm_block_at p ss.sym_base.as_pc
      [AsmPush (encode_num_bytes off); AsmOp "MLOAD"] /\
    mem_sval_at ss.sym_mem_labels off sv /\ op_kind_ok_at sh fn ret op sv ==>
    ?ss' sv'. sym_steps p env 2 ss = SymOK ss' /\
      ss'.sym_stack = sv' :: ss.sym_stack /\ op_kind_ok_at sh fn ret op sv' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + 2 /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  rpt strip_tac >>
  qabbrev_tac `mid = ss with <|
    sym_base := asm_next (ss.sym_base with as_stack := []);
    sym_stack := Val (n2w off) :: ss.sym_stack |>` >>
  `sym_steps p env 1 ss = SymOK mid` by
    (simp[Abbr `mid`, NoAsms] >> irule sym_steps_push_offset >>
     gvs[stackOpSimTheory.asm_block_at_cons]) >>
  `asm_block_at p mid.sym_base.as_pc [AsmOp "MLOAD"] /\
   mid.sym_stack = Val (n2w off) :: ss.sym_stack /\
   mem_sval_at mid.sym_mem_labels (w2n (n2w off : bytes32)) sv` by
    gvs[Abbr `mid`, asm_next_def, stackOpSimTheory.asm_block_at_cons,
        wordsTheory.w2n_n2w] >>
  drule_all sym_steps_mload_kind_at >>
  disch_then (qspec_then `env` strip_assume_tac) >>
  qexistsl_tac [`ss'`, `sv'`] >>
  conj_tac >- (drule_all sym_steps_compose >> simp[]) >>
  gvs[Abbr `mid`, asm_next_def]
QED

Theorem sym_kinds_ok_restore_at:
  !cp fn ret srest ps ss ss' sv initial_fmp lo off.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    op_kind_ok_at sh fn ret (spill_lookup off ps.ps_spilled) sv /\
    ss'.sym_stack = sv :: ss.sym_stack /\
    ss'.sym_mem_labels = ss.sym_mem_labels ==>
    sym_kinds_ok_at sh cp fn ret srest
      (apply_prefix_op initial_fmp lo (SORestore off) ps) ss'
Proof
  simp[sym_kinds_ok_at_def, apply_prefix_op_def, stackModelTheory.stack_push_def,
       finite_mapTheory.DOMSUB_FLOOKUP_THM] >> rpt strip_tac
  >- (qexists_tac `sv :: top` >> simp[]) >>
  metis_tac[]
QED

Theorem sym_prefix_restore_at:
  !cp fn ret srest ps ss initial_fmp lo p env off.
    spill_op_wf ps (SORestore off) /\ sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc (exec_stack_op initial_fmp (SORestore off)) ==>
    ?ss'. sym_steps p env 2 ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (apply_prefix_op initial_fmp lo (SORestore off) ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + 2 /\
      ss'.sym_mem_labels = ss.sym_mem_labels
Proof
  simp[spill_op_wf_def, exec_stack_op_def] >> rpt strip_tac >>
  `FLOOKUP ps.ps_spilled (spill_lookup off ps.ps_spilled) = SOME off` by
    (irule spill_lookup_flookup >> metis_tac[]) >>
  `?sv. op_kind_ok_at sh fn ret (spill_lookup off ps.ps_spilled) sv /\
        mem_sval_at ss.sym_mem_labels off sv` by
    metis_tac[sym_kinds_ok_at_def] >>
  drule_all sym_steps_restore_kind_at >>
  disch_then (qspec_then `env` strip_assume_tac) >>
  qexists_tac `ss'` >> simp[] >>
  irule sym_kinds_ok_restore_at >> simp[] >> metis_tac[]
QED

Theorem sym_steps_spill:
  !p env ss off sv stk.
    off < dimword(:256) /\ ss.sym_stack = sv :: stk /\
    asm_block_at p ss.sym_base.as_pc
      [AsmPush (encode_num_bytes off); AsmOp "MSTORE"] ==>
    ?ss'. sym_steps p env 2 ss = SymOK ss' /\ ss'.sym_stack = stk /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + 2 /\
      mem_sval_at ss'.sym_mem_labels off sv /\
      (!b. ~in_mem_range off 32 b ==>
        FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  rpt strip_tac >>
  qabbrev_tac `mid = ss with <|
    sym_base := asm_next (ss.sym_base with as_stack := []);
    sym_stack := Val (n2w off) :: ss.sym_stack |>` >>
  `sym_steps p env 1 ss = SymOK mid` by
    (simp[Abbr `mid`, NoAsms] >> irule sym_steps_push_offset >>
     gvs[stackOpSimTheory.asm_block_at_cons]) >>
  `asm_block_at p mid.sym_base.as_pc [AsmOp "MSTORE"] /\
   mid.sym_stack = Val (n2w off) :: sv :: stk` by
    gvs[Abbr `mid`, asm_next_def, stackOpSimTheory.asm_block_at_cons] >>
  drule_all sym_steps_mstore >>
  disch_then (qspec_then `env` strip_assume_tac) >>
  qexists_tac `ss'` >>
  conj_tac >- (drule_all sym_steps_compose >> simp[]) >>
  gvs[Abbr `mid`, asm_next_def, wordsTheory.w2n_n2w]
QED

Theorem mem_sval_at_disjoint_store:
  !labs labs' off off' sv.
    (off' + 32 <= off \/ off + 32 <= off') /\
    (!b. ~in_mem_range off 32 b ==> FLOOKUP labs' b = FLOOKUP labs b) /\
    mem_sval_at labs off' sv ==>
    mem_sval_at labs' off' sv
Proof
  rpt strip_tac >>
  `!b. in_mem_range off' 32 b ==> FLOOKUP labs' b = FLOOKUP labs b` by
    (rpt strip_tac >> first_x_assum irule >> gvs[in_mem_range_def]) >>
  drule mem_sval_at_cong >> simp[]
QED

Theorem sym_spilled_store_kinds_at:
  !cp fn ret srest ps ss labs' off op sv.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\ spill_op_wf ps (SOSpill off) /\
    op_kind_ok_at sh fn ret op sv /\ mem_sval_at labs' off sv /\
    (!b. ~in_mem_range off 32 b ==>
      FLOOKUP labs' b = FLOOKUP ss.sym_mem_labels b) ==>
    !op' off'. FLOOKUP (ps.ps_spilled |+ (op, off)) op' = SOME off' ==>
      ?sv'. op_kind_ok_at sh fn ret op' sv' /\ mem_sval_at labs' off' sv'
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp[finite_mapTheory.FLOOKUP_UPDATE] >>
  Cases_on `op = op'` >- (gvs[] >> metis_tac[]) >>
  simp[] >> strip_tac >>
  `?sv'. op_kind_ok_at sh fn ret op' sv' /\
         mem_sval_at ss.sym_mem_labels off' sv'` by
    metis_tac[sym_kinds_ok_at_def] >>
  qexists_tac `sv'` >> simp[] >>
  irule mem_sval_at_disjoint_store >>
  qexistsl_tac [`ss.sym_mem_labels`, `off`] >>
  gvs[spill_op_wf_def] >> metis_tac[]
QED

Theorem sym_kinds_ok_spill_at:
  !cp fn ret srest ps ss ss' sv stk initial_fmp lo off.
    sym_kinds_ok_at sh cp fn ret srest ps ss /\ 1 <= LENGTH ps.ps_stack /\
    spill_op_wf ps (SOSpill off) /\ ss.sym_stack = sv :: stk /\
    ss'.sym_stack = stk /\ mem_sval_at ss'.sym_mem_labels off sv /\
    (!b. ~in_mem_range off 32 b ==>
      FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b) /\
    (!b. in_mem_range off 32 b ==> context_spill_byte cp b) ==>
    sym_kinds_ok_at sh cp fn ret srest
      (apply_prefix_op initial_fmp lo (SOSpill off) ps) ss'
Proof
  rpt strip_tac >> rename1 `sym_kinds_ok_at sh ctx fn ret srest ps ss` >>
  `op_kind_ok_at sh fn ret (stack_peek 0 ps.ps_stack) sv` by
    (drule sym_kinds_ok_peek_at >> disch_then (qspec_then `1` mp_tac) >>
     simp[stackModelTheory.stack_peek_def, EL]) >>
  `sym_kinds_ok_at sh ctx fn ret srest
    (ps with ps_stack := TAKE (LENGTH ps.ps_stack - 1) ps.ps_stack)
    (ss with <|sym_base := ss'.sym_base; sym_stack := DROP 1 ss.sym_stack|>)` by
    (irule sym_kinds_ok_pop_at >> simp[]) >>
  `!op' off'. FLOOKUP (ps.ps_spilled |+ (stack_peek 0 ps.ps_stack, off)) op' = SOME off' ==>
    ?sv'. op_kind_ok_at sh fn ret op' sv' /\ mem_sval_at ss'.sym_mem_labels off' sv'` by
    metis_tac[sym_spilled_store_kinds_at] >>
  `!b. b IN FDOM ss'.sym_mem_labels ==> context_spill_byte ctx b` by
    (ho_match_mp_tac (Q.ISPECL
       [`in_mem_range off 32`, `ss.sym_mem_labels`]
       (Q.GENL [`P`, `labs`] mem_labels_frame_domain)) >>
     gvs[sym_kinds_ok_at_def]) >>
  `DROP 1 ss.sym_stack = stk` by simp[] >>
  gvs[sym_kinds_ok_at_def, apply_prefix_op_def, stackModelTheory.stack_pop_def] >>
  metis_tac[]
QED

Theorem sym_prefix_spill_at:
  !cp fn ret srest ps ss initial_fmp lo p env off R.
    1 <= LENGTH ps.ps_stack /\ spill_op_wf ps (SOSpill off) /\
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    (!b. in_mem_range off 32 b ==> R b /\ context_spill_byte cp b) /\
    asm_block_at p ss.sym_base.as_pc (exec_stack_op initial_fmp (SOSpill off)) ==>
    ?ss'. sym_steps p env 2 ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest
        (apply_prefix_op initial_fmp lo (SOSpill off) ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + 2 /\
      (!b. ~R b ==> FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  rpt strip_tac >>
  `ss.sym_stack <> []` by
    (gvs[sym_kinds_ok_at_def] >> drule LIST_REL_LENGTH >>
     Cases_on `top` >> gvs[]) >>
  Cases_on `ss.sym_stack` >- gvs[] >> rename1 `ss.sym_stack = sv :: stk` >>
  `off < dimword(:256)` by gvs[spill_op_wf_def] >>
  `asm_block_at p ss.sym_base.as_pc
    [AsmPush (encode_num_bytes off); AsmOp "MSTORE"]` by gvs[exec_stack_op_def] >>
  drule_all sym_steps_spill >> disch_then (qspec_then `env` strip_assume_tac) >>
  qexists_tac `ss'` >> simp[] >>
  conj_tac >- (irule sym_kinds_ok_spill_at >> metis_tac[]) >>
  metis_tac[]
QED

Theorem sym_prefix_op_sim_at:
  !op initial_fmp lo p env cp fn ret srest R ps ss.
    is_prefix_op op /\ (!l d. op <> SOPushOfst l d) /\
    FST (stack_op_wf lo op (LENGTH ps.ps_stack)) /\ spill_op_wf ps op /\
    (!off b. op = SOSpill off /\ in_mem_range off 32 b ==>
       R b /\ context_spill_byte cp b) /\
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc (exec_stack_op initial_fmp op) ==>
    ?ss'. sym_steps p env (LENGTH (exec_stack_op initial_fmp op)) ss = SymOK ss' /\
      sym_kinds_ok_at sh cp fn ret srest (apply_prefix_op initial_fmp lo op ps) ss' /\
      ss'.sym_base.as_pc = ss.sym_base.as_pc + LENGTH (exec_stack_op initial_fmp op) /\
      (!b. ~R b ==> FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  Cases_on `op` >> simp[is_prefix_op_def, stack_op_wf_def] >> rpt strip_tac
  >~ [`exec_stack_op initial_fmp (SOPush arg)`] >-
      (Cases_on `arg` >>
       gvs[exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def] >>
       metis_tac[SRULE [exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def]
         sym_prefix_push_lit_at, sym_prefix_push_label_at,
         SRULE [exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def]
         sym_prefix_push_var_at, arithmeticTheory.ADD_COMM])
  >~ [`exec_stack_op initial_fmp (SOPushLabel l)`] >-
      (gvs[exec_stack_op_def, apply_prefix_op_def, apply_simple_op_def] >>
       metis_tac[sym_prefix_push_label_at, arithmeticTheory.ADD_COMM])
  >~ [`exec_stack_op initial_fmp (SOPop k)`] >-
      (drule_all sym_prefix_pop_at >> simp[exec_stack_op_def] >> metis_tac[])
  >~ [`exec_stack_op initial_fmp (SOSwap k)`] >-
      (drule_all sym_prefix_swap_at >> simp[exec_stack_op_def] >> metis_tac[])
  >~ [`exec_stack_op initial_fmp (SODup k)`] >-
      (drule_all sym_prefix_dup_at >> simp[exec_stack_op_def] >> metis_tac[])
  >~ [`exec_stack_op initial_fmp (SOPoke k arg)`] >-
      (drule sym_prefix_poke_at >> metis_tac[arithmeticTheory.ADD_COMM])
  >~ [`exec_stack_op initial_fmp (SOSpill off)`] >-
      (drule_all sym_prefix_spill_at >> simp[exec_stack_op_def] >> metis_tac[])
  >~ [`exec_stack_op initial_fmp (SORestore off)`] >-
      (drule_all sym_prefix_restore_at >> simp[exec_stack_op_def] >> metis_tac[])
  >~ [`exec_stack_op initial_fmp (SOInitialFmp bound)`] >-
      (drule_all sym_prefix_initial_fmp_at >> simp[exec_stack_op_def] >> metis_tac[])
  >~ [`exec_stack_op initial_fmp (SOLabel l)`] >-
      (drule_all sym_prefix_label_at >> simp[exec_stack_op_def] >> metis_tac[])
QED

(* A prefix of planner ops with no SOPushOfst (codegen emits one only for
   OFFSET, which unit_shape_ok excludes), whose spills write inside the
   byte set R and the context's spill regions, steps symbolically to the
   state the planner predicts, kinds kept and the label bytes outside R
   unchanged. *)
Theorem sym_prefix_ops_sim_at:
  !ops initial_fmp lo p env cp fn ret srest R ps ss.
    prefix_wf lo (LENGTH ps.ps_stack) ops /\
    prefix_spill_wf initial_fmp lo ops ps /\
    EVERY is_prefix_op ops /\
    EVERY (\op. !l d. op <> SOPushOfst l d) ops /\
    (!off b. MEM (SOSpill off) ops /\ in_mem_range off 32 b ==>
       R b /\ context_spill_byte cp b) /\
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc (execute_plan initial_fmp ops) ==>
    ?ss'. sym_steps p env (LENGTH (execute_plan initial_fmp ops)) ss =
            SymOK ss' /\
          sym_kinds_ok_at sh cp fn ret srest
            (apply_prefix_ops initial_fmp lo ops ps) ss' /\
          ss'.sym_base.as_pc =
            ss.sym_base.as_pc + LENGTH (execute_plan initial_fmp ops) /\
          (!b. ~R b ==>
               FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  Induct_on `ops`
  >- simp[execute_plan_def, apply_prefix_ops_def, asmSpliceTheory.sym_steps_def] >>
  suspend "cons"
QED

Resume sym_prefix_ops_sim_at[cons]:
  simp[prefix_spill_wf_def, EVERY_DEF, planWfTheory.prefix_wf_cons,
       pairTheory.pair_case_def, pairTheory.UNCURRY] >>
  rpt strip_tac >> rename1 `is_prefix_op op` >>
  rename1 `sym_kinds_ok_at sh ctx fn ret srest ps ss` >>
  `asm_block_at p ss.sym_base.as_pc (exec_stack_op initial_fmp op) /\
   asm_block_at p (ss.sym_base.as_pc + LENGTH (exec_stack_op initial_fmp op))
     (execute_plan initial_fmp ops)` by
    gvs[execute_plan_def, stackOpSimTheory.asm_block_at_append] >>
  `!off b. op = SOSpill off /\ in_mem_range off 32 b ==>
     R b /\ context_spill_byte ctx b` by metis_tac[MEM] >>
  drule_all sym_prefix_op_sim_at >>
  disch_then (qspec_then `env` strip_assume_tac) >>
  `prefix_wf lo (LENGTH (apply_prefix_op initial_fmp lo op ps).ps_stack) ops` by
    simp[apply_prefix_op_length] >>
  `!off b. MEM (SOSpill off) ops /\ in_mem_range off 32 b ==>
    R b /\ context_spill_byte ctx b` by metis_tac[] >>
  `asm_block_at p ss'.sym_base.as_pc (execute_plan initial_fmp ops)` by gvs[] >>
  qpat_x_assum `!initial_fmp lo p env cp fn ret srest R ps ss. _`
    (drule_all_then (qspec_then `env` strip_assume_tac)) >>
  qexists_tac `ss''` >>
  conj_tac >-
    (drule_all sym_steps_compose >> simp[execute_plan_def]) >>
  gvs[apply_prefix_ops_def, execute_plan_def] >>
  metis_tac[arithmeticTheory.ADD_ASSOC, arithmeticTheory.ADD_COMM]
QED

Finalise sym_prefix_ops_sim_at

Theorem sym_prefix_ops_sim =
  PURE_REWRITE_RULE [sym_kinds_ok_at_o1, op_kind_ok_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`] sym_prefix_ops_sim_at)

Theorem sym_pop_numeric_at:
  !n ps p env cp fn ret srest initial_fmp R ss.
    n <= LENGTH ps.ps_stack /\
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    asm_block_at p ss.sym_base.as_pc (execute_plan initial_fmp [SOPop n]) ==>
    ?out. sym_steps p env (LENGTH (execute_plan initial_fmp [SOPop n])) ss = SymOK out /\
      sym_kinds_ok_at sh cp fn ret srest
        (ps with ps_stack := stack_pop n ps.ps_stack) out /\
      out.sym_base.as_pc = ss.sym_base.as_pc +
        LENGTH (execute_plan initial_fmp [SOPop n]) /\
      (!b. ~R b ==> FLOOKUP out.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  rpt strip_tac >>
  `ps with ps_stack := stack_pop n ps.ps_stack =
     apply_prefix_ops initial_fmp FEMPTY [SOPop n] ps` by
    simp[mixedPrefixSimTheory.apply_prefix_ops_def,
      mixedPrefixSimTheory.apply_prefix_op_def, strongPrefixSimTheory.apply_simple_op_def,
      stackModelTheory.stack_pop_def] >>
  pop_assum SUBST1_TAC >> irule sym_prefix_ops_sim_at >>
  simp[prefixExecTheory.prefix_wf_def, prefixExecTheory.stack_op_wf_def,
    mixedPrefixSimTheory.prefix_spill_wf_def, mixedPrefixSimTheory.spill_op_wf_def,
    prefixSimTheory.is_prefix_op_def]
QED
