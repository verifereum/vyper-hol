(*
 * Dead Store Elimination — Proofs
 *
 * Precondition set (mathematically sound):
 *   - alloca_inv s:
 *       alloca regions are non-overlapping + alloca_next valid.
 *       Preserved by step_inst (proven: alloca_inv_step_inst).
 *       Needed by ma_may_alias_sound (allocas_non_overlapping s).
 *   - alloca_safe_access fn (alloca_roots fn) s:
 *       at state s, every memory access through a pointer-derived
 *       variable stays within its alloca region bounds.
 *       This ensures memloc_within_alloca for every access, which
 *       ma_may_alias_sound also requires.
 *       Vacuously true at initial state (FEMPTY allocas).
 *   - step_preserves_safety fn (alloca_roots fn):
 *       static property of the code — every non-terminator,
 *       non-ext-call step preserves alloca_safe_access +
 *       ptrs_in_alloca_bounds. This bridges from entry-state
 *       vacuity to per-reachable-state soundness.
 *   - all_dead_stores: analysis output is correct (unchanged)
 *
 * Previous preconditions (alloca_inv + bp_ptrs_bounded + bp_ptr_sound)
 * were vacuously true at entry (FEMPTY allocas/vars), allowing
 * cross-allocation aliasing. bp_ptrs_bounded checks
 * memloc_within_alloca per-state, but none of the preconditions
 * established it at reachable states. step_preserves_safety is the
 * missing piece — it is a static code property (not per-state),
 * so it cannot be vacuously true.
 *
 * dse_function_space_correct_FALSE1 records error asymmetry.
 *
 * DLOAD fix: all_dead_stores now requires inst.inst_outputs = [].
 * This excludes DLOAD (which writes to memory AND produces an output
 * variable) from being classified as dead. NOP'ing DLOAD would
 * remove its output, breaking dse_equiv's variable agreement check.
 * Python doesn't check variable mappings (only EVM-observable effects),
 * but HOL4's dse_equiv checks !v. lookup_var v s1 = lookup_var v s2.
 *)

Theory deadStoreElimProofs
Ancestors
  venomFnInstsProofs deadStoreElimComposition deadStoreElimCertificate decoratedExecution
  deadStoreElimStructure deadStoreElimSafety deadStoreElimEquiv deadStoreElimFrame deadStoreElimDefs passSimulationProps basePtrProps passSharedProps While
  venomMemProps venomMemProofs memAliasDefs passSharedField cfgAnalysisProps
  stateEquiv stateEquivProps venomState venomInst venomInstProps
  passSimulationDefs passSharedDefs execEquivParamDefs
  vfmTypes vfmState byte fcp memLocDefs
  dfIterateDefs finite_map basePtrDefs
  venomExecSemantics allocaRemapDefs pointerConfinedDefs pointerConfinedProps
  venomEffects oracleExecProps
  passTransform
Libs
  BasicProvers deadStoreElimFrameLib

val _ = augment_srw_ss [deadStoreElimFrameLib.frame_ss];

(* Terminal relation and result-composition lemmas live in deadStoreElimEquiv. *)


(* ===== Single-pass correctness helpers ===== *)


(* H1 is shared by deadStoreElimSafety. *)

(* Structural helpers H2--H4 live in deadStoreElimStructure. *)

(* Add effect definitions to computeLib for EVAL capability *)
val _ = computeLib.add_funs
  [write_effects_def, read_effects_def, is_memory_def_opcode_def,
   empty_effects_def, all_effects_def, effects_in_space_def, is_terminator_def]

(* Space-to-effect mapping, matching the case expression in effects_in_space_def.
   Same incomplete pattern match: Immutables and Data get ARB (matching effects_in_space). *)
Definition space_effect_def:
  space_effect (space:addr_space) =
    case space of
      AddrSp_Memory => Eff_MEMORY
    | AddrSp_Storage => Eff_STORAGE
    | AddrSp_Transient => Eff_TRANSIENT
    | AddrSp_Calldata => Eff_MEMORY
    | AddrSp_Code => Eff_MEMORY
    | AddrSp_Returndata => Eff_MEMORY
End

Theorem effects_in_space_notin_write_effects:
  !space inst eff.
    effects_in_space space inst /\ eff <> space_effect space ==>
    eff NOTIN write_effects inst.inst_opcode
Proof
  Cases_on `space` >> simp[effects_in_space_def, space_effect_def] >>
  rpt strip_tac >> CCONTR_TAC >> gvs[pred_setTheory.SUBSET_DEF]
QED
(* Classification lemma: Memory space opcodes satisfying both
   is_memory_def_opcode and effects_in_space *)
Theorem is_memory_def_opcode_memory_effects_in_space:
  !inst.
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst ==>
    inst.inst_opcode = MSTORE \/ inst.inst_opcode = MSTORE8 \/
    inst.inst_opcode = MCOPY \/ inst.inst_opcode = DLOAD \/
    inst.inst_opcode = DLOADBYTES \/ inst.inst_opcode = CODECOPY \/
    inst.inst_opcode = CALLDATACOPY
Proof
  gen_tac >> simp[Once effects_in_space_def, Once is_memory_def_opcode_def] >> Cases_on `inst.inst_opcode` >> EVAL_TAC
QED

(* Classification lemma: Storage space — SSTORE is the only opcode that
   is a memory-def opcode for Storage AND has all effects in Storage *)
Theorem effects_in_space_storage_is_sstore:
  !inst.
    is_memory_def_opcode AddrSp_Storage inst.inst_opcode /\
    effects_in_space AddrSp_Storage inst ==>
    inst.inst_opcode = SSTORE
Proof
  gen_tac >> simp[Once effects_in_space_def, Once is_memory_def_opcode_def] >> Cases_on `inst.inst_opcode` >> EVAL_TAC
QED

(* Classification lemma: Transient space — TSTORE is the only opcode that
   is a memory-def opcode for Transient AND has all effects in Transient *)
Theorem effects_in_space_transient_is_tstore:
  !inst.
    is_memory_def_opcode AddrSp_Transient inst.inst_opcode /\
    effects_in_space AddrSp_Transient inst ==>
    inst.inst_opcode = TSTORE
Proof
  gen_tac >> simp[Once effects_in_space_def, Once is_memory_def_opcode_def] >> Cases_on `inst.inst_opcode` >> EVAL_TAC
QED

Theorem sload_sstore_disjoint:
  !key1 key2 val s. key1 <> key2 ==> sload key2 (sstore key1 val s) = sload key2 s
Proof
  rpt strip_tac >> simp[sload_def, sstore_def, contract_storage_def, lookup_storage_def, update_storage_def, lookup_account_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem tload_tstore_disjoint:
  !key1 key2 val s. key1 <> key2 ==> tload key2 (tstore key1 val s) = tload key2 s
Proof
  rpt strip_tac >> simp[tload_def, tstore_def, contract_transient_def, lookup_storage_def, update_storage_def, combinTheory.APPLY_UPDATE_THM]
QED

(* Memory-def opcodes are not ALLOCA operations.
   ALLOCA has empty write_effects, so no effect can be in write_effects ALLOCA,
   which makes is_memory_def_opcode false for ALLOCA. *)
Triviality is_memory_def_opcode_not_alloca_op:
  !space op. is_memory_def_opcode space op ==> ~is_alloca_op op
Proof
  Cases_on `space` >> Cases_on `op` >> EVAL_TAC
QED

(* effects_in_space with is_memory_def_opcode excludes INVOKE.
   INVOKE's write/read effects contain multiple effect types, so they can't
   be a subset of any singleton {space_eff}. EVAL-verified for all spaces. *)
Triviality effects_in_space_not_invoke:
  !space inst.
    is_memory_def_opcode space inst.inst_opcode /\
    effects_in_space space inst ==> inst.inst_opcode <> INVOKE
Proof
  gen_tac >>
  Cases_on `space` >>
  simp[Once effects_in_space_def, Once is_memory_def_opcode_def, space_effect_def] >>
  Cases_on `inst.inst_opcode` >> EVAL_TAC
QED

(* A dead store confined to one space is not an oracle call. *)
Theorem effects_in_space_not_oracle_call:
  effects_in_space space inst ==>
  inst.inst_opcode <> CALL /\ inst.inst_opcode <> STATICCALL /\
  inst.inst_opcode <> DELEGATECALL /\
  inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2
Proof
  Cases_on `space` >>
  simp[Once effects_in_space_def, Once is_memory_def_opcode_def, space_effect_def] >>
  Cases_on `inst.inst_opcode` >> EVAL_TAC >> simp[] >>
  rpt strip_tac >> metis_tac[effect_distinct]
QED

(* ===== Per-instruction dead store simulation ===== *)

(* Executing a memory-def opcode with empty outputs and effects confined
   to target space produces a state that is dse_equiv space-related
   to the original. This is the core per-instruction correctness lemma. *)
Theorem dse_dead_store_step_sim_ok:
  !dead_ids space fuel ctx inst s s'.
    step_inst fuel ctx inst s = OK s' /\
    is_memory_def_opcode space inst.inst_opcode /\
    inst.inst_outputs = [] /\
    effects_in_space space inst ==>
    dse_equiv space s' s
Proof
  rpt strip_tac >>
  imp_res_tac memory_def_opcode_not_terminator >>
  imp_res_tac is_memory_def_opcode_not_alloca_op >>
  imp_res_tac effects_in_space_not_invoke >>
  imp_res_tac effects_in_space_not_oracle_call >>
  imp_res_tac step_inst_noninvoke_oracle >>
  `inst.inst_opcode <> GAS` by
    (strip_tac >> Cases_on `space` >> gvs[is_memory_def_opcode_def, write_effects_def, empty_effects_def]) >>
  imp_res_tac step_inst_noninvoke_gas_readings >>
  imp_res_tac effects_in_space_notin_write_effects >>
  Cases_on `(space:addr_space)` >> gvs[is_memory_def_opcode_def, space_effect_def] >>
  simp[dse_equiv_def] >>
  rpt conj_tac >>
  TRY (gen_tac >> drule step_preserves_non_output_vars >> simp[] >> NO_TAC) >>
  TRY (drule step_preserves_halted >> simp[] >> NO_TAC) >>
  TRY (drule step_preserves_call_ctx >> simp[] >> NO_TAC) >>
  TRY (drule step_preserves_tx_ctx >> simp[] >> NO_TAC) >>
  TRY (drule step_preserves_block_ctx >> simp[] >> NO_TAC) >>
  TRY (drule step_preserves_code >> simp[] >> NO_TAC) >>
  TRY (drule step_preserves_data_section >> simp[] >> NO_TAC) >>
  TRY (drule step_preserves_labels >> simp[] >> NO_TAC) >>
  TRY (drule step_preserves_params >> simp[] >> NO_TAC) >>
  TRY (drule step_preserves_prev_hashes >> simp[] >> NO_TAC) >>
  TRY (drule step_inst_non_alloca_non_term_preserves_allocas >> simp[] >> NO_TAC) >>
  metis_tac[effect_distinct, write_effects_sound_transient, write_effects_sound_memory,
            write_effects_sound_accounts, write_effects_sound_returndata,
            write_effects_sound_log, write_effects_sound_immutables]
QED

(* H5, terminator preservation, lives in deadStoreElimStructure. *)

Triviality w2n_32_256:
  w2n (32w:256 word) = 32
Proof
  simp[wordsTheory.w2n_n2w, wordsTheory.dimword_def, dimindex_256]
QED

Triviality w2n_100_256:
  w2n (100w:256 word) = 100
Proof
  simp[wordsTheory.w2n_n2w, wordsTheory.dimword_def, dimindex_256]
QED

(* ===== ERROR ASYMMETRY COUNTEREXAMPLE: Frozen theorems are FALSE ===== *)
(*
   Root cause: A dead store instruction with an undefined operand errors
   in the original (eval_operand returns NONE for Var not in vs_vars),
   but the NOP'd version succeeds (NOP returns OK s). lift_result R
   (Error e) (Halt s) = F, so the frozen lift_result conclusion fails.

   The all_dead_stores precondition is PURELY STATIC — it checks opcode,
   write location fixedness, effects, liveness — but does NOT require
   instruction operands to be defined at runtime. So all_dead_stores
   can hold even when the instruction's value operand is undefined.

   cex2_fn: Block A with MSTORE [Lit 100w; Var "undef"] (id=0), STOP (id=1)
   - bp_analyze = FEMPTY (no ALLOCAs)
   - bp_get_write_location = offset=SOME 100, size=SOME 32, alloca=NONE, volatile=F
   - ml_is_fixed = T, not volatile, outputs_unused, effects_in_space all hold
   - dse_mem_def_live = F (STOP doesn't read memory, no CFG successors)
   - alloca_roots cex2_fn = {} (no ALLOCA ops)
   - alloca_inv, alloca_safe_access, step_preserves_safety: all vacuously true

   Tightest fix: add Error disjunct to conclusion:
     (?e. run_blocks fuel ctx fn s = Error e) \/
     lift_result (dse_equiv space) ...
   OR: add runtime-definedness precondition for dead store operands.
*)

Definition cex2_fn_def:
  cex2_fn = mk_raw_function "cex2" [
    <| bb_label := "A"; bb_instructions := [
      <| inst_id := 0; inst_opcode := MSTORE;
         inst_operands := [Lit 100w; Var "undef"];
         inst_outputs := [];
         inst_error_msg := NONE; inst_alloc_pin := NONE |>;
      <| inst_id := 1; inst_opcode := STOP;
         inst_operands := [];
         inst_outputs := [];
         inst_error_msg := NONE; inst_alloc_pin := NONE |>
    ] |>
  ]
End

Definition cex2_analysis_fn_def:
  cex2_analysis_fn (sp:addr_space) (fn':ir_function) =
    if sp = AddrSp_Memory /\ fn' = cex2_fn then {0:num} else {}
End

Definition cex2_state_def:
  cex2_state = (init_venom_state "A") with <|
    vs_transient := K (K 0w);
    vs_accounts := K ARB; vs_call_ctx := ARB;
    vs_tx_ctx := ARB; vs_block_ctx := ARB;
    vs_labels := FEMPTY |+ ("A", 0w)
  |>
End

Triviality cex2_orig_errors:
  run_blocks 2 ARB cex2_fn cex2_state = Error "undefined operand"
Proof
  simp[Once run_blocks_def] >>
  simp[cex2_fn_def, mk_raw_function_def, cex2_state_def, lookup_block_def] >>
  simp[Once exec_block_def, get_instruction_def] >>
  simp[step_inst_non_invoke, step_inst_base_def] >>
  EVAL_TAC
QED

Definition cex2_fn_trans_def:
  cex2_fn_trans = mk_raw_function "cex2" [
    <| bb_label := "A"; bb_instructions := [
      <| inst_id := 0; inst_opcode := NOP;
         inst_operands := []; inst_outputs := []; inst_error_msg := NONE; inst_alloc_pin := NONE |>;
      <| inst_id := 1; inst_opcode := STOP;
         inst_operands := []; inst_outputs := []; inst_error_msg := NONE; inst_alloc_pin := NONE |>
    ] |>
  ]
End


Definition cex2_fn_clear_def:
  cex2_fn_clear = mk_raw_function "cex2" [
    <| bb_label := "A"; bb_instructions := [
      <| inst_id := 1; inst_opcode := STOP;
         inst_operands := []; inst_outputs := []; inst_error_msg := NONE; inst_alloc_pin := NONE |>
    ] |>
  ]
End

Triviality cex2_trans_eq:
  dse_single_pass {0} AddrSp_Memory cex2_fn = cex2_fn_trans
Proof
  simp[dse_single_pass_def, function_map_transform_def,
       block_map_transform_def, listTheory.MAP,
       cex2_fn_def, cex2_fn_trans_def, mk_raw_function_def, dse_inst_def,
       mk_nop_inst_def, is_memory_def_opcode_def, is_terminator_def,
       write_effects_def, pred_setTheory.IN_INSERT,
       pred_setTheory.NOT_IN_EMPTY]
QED

Triviality cex2_alloca_roots_empty:
  alloca_roots cex2_fn = {}
Proof
  simp[alloca_roots_def, cex2_fn_def, mk_raw_function_def, fn_insts_def,
       fn_insts_blocks_def, inst_output_def, is_alloca_op_def,
       pred_setTheory.EXTENSION, PULL_EXISTS, listTheory.MEM,
       listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `inst.inst_opcode` >> gvs[]
QED

Triviality cex2_alloca_inv:
  alloca_inv cex2_state
Proof
  irule alloca_inv_empty >>
  simp[cex2_state_def, init_venom_state_def]
QED

Triviality cex2_bp_analyze:
  bp_analyze (cfg_analyze cex2_fn) cex2_fn = FEMPTY
Proof
  EVAL_TAC
QED

(* ===== pointer_derived_vars with empty roots ===== *)
(* When no variables are roots for alloca tracking, no variables are
   pointer-derived either. This makes alloca_safe_access and
   ptrs_in_alloca_bounds with empty roots vacuously true. *)

Triviality operand_in_empty_F[local]:
  !x. (case x of Lit _ => F | Var v => MEM v [] | Label _ => F) = F
Proof
  Cases >> simp[]
QED

Triviality FLAT_MAP_K_nil[local]:
  !l. FLAT (MAP (\x:'a. []) l) = []
Proof
  Induct >> simp[]
QED

Triviality pointer_use_step_empty:
  !fn. pointer_use_step fn [] = []
Proof
  simp[pointer_use_step_def, operand_in_empty_F, FLAT_MAP_K_nil]
QED

Triviality pointer_use_step_step_empty:
  !fn. pointer_use_step_step fn [] = NONE
Proof
  simp[pointer_use_step_step_def, pointer_use_step_empty, LET_DEF]
QED

Triviality pointer_use_vars_empty:
  !fn. pointer_use_vars fn [] = []
Proof
  rpt gen_tac >> simp[pointer_use_vars_def] >>
  once_rewrite_tac[WhileTheory.OWHILE_THM] >>
  simp[sumTheory.ISL, sumTheory.OUTL, pointer_use_step_step_empty] >>
  once_rewrite_tac[WhileTheory.OWHILE_THM] >>
  simp[sumTheory.ISL]
QED

Triviality pointer_derived_vars_empty:
  !fn. pointer_derived_vars fn {} = {}
Proof
  simp[pointer_derived_vars_def, pointer_use_vars_empty,
       listTheory.SET_TO_LIST_EMPTY, listTheory.SET_TO_LIST_INV]
QED

Triviality alloca_safe_access_FEMPTY_allocas:
  !fn s. pointer_derived_vars fn {} = {} /\ s.vs_allocas = FEMPTY ==>
         alloca_safe_access fn {} s
Proof
  simp[alloca_safe_access_def, pointer_derived_vars_empty, LET_DEF,
       FLOOKUP_EMPTY, pred_setTheory.NOT_IN_EMPTY]
QED

(* When pointer_derived_vars is empty, alloca_safe_access is vacuously
   true (clause 2 quantifies over v IN pv which is empty).
   Clause 1 (off + asz <= LENGTH vs_memory) was removed from
   alloca_safe_access, so no LENGTH reasoning needed. *)
Triviality alloca_safe_access_empty_pv[local]:
  !fn roots s.
    pointer_derived_vars fn roots = {} ==>
    alloca_safe_access fn roots s
Proof
  simp[alloca_safe_access_def, LET_DEF, pred_setTheory.NOT_IN_EMPTY]
QED

(* cex2_fn only has MSTORE and STOP instructions — standalone helper to
   avoid expensive EVAL inside cex2_step_preserves_safety. *)
Triviality cex2_fn_only_mstore_and_stop[local]:
  !inst. MEM inst (fn_insts cex2_fn) ==> inst.inst_opcode = MSTORE \/ inst.inst_opcode = STOP
Proof
  EVAL_TAC >> rpt strip_tac >> gvs[]
QED

(* cex2_fn has no ALLOCA instructions, so alloca_roots = {}.
   step_preserves_safety cex2_fn (alloca_roots fn):
   - Only non-term instruction is MSTORE (STOP is terminator)
   - MSTORE preserves allocas (not ALLOCA, not INVOKE)
   - ptrs_in_alloca_bounds vacuously true (empty pointer-derived vars)
   - alloca_safe_access vacuously true (empty pointer-derived vars,
     clause 2 quantifies over v IN pv = {}) *)
Triviality cex2_step_preserves_safety:
  step_preserves_safety cex2_fn (alloca_roots cex2_fn)
Proof
  simp[cex2_alloca_roots_empty, step_preserves_safety_def] >>
  rpt gen_tac >> strip_tac >>
  `inst.inst_opcode = MSTORE \/ inst.inst_opcode = STOP` by
    metis_tac[cex2_fn_only_mstore_and_stop, MEM_fn_insts] >>
  (* STOP is a terminator, contradicting the hypothesis *)
  `inst.inst_opcode <> STOP` by (
    CCONTR_TAC >> `is_terminator STOP` by EVAL_TAC >> gvs[]) >>
  `inst.inst_opcode = MSTORE` by gvs[] >>
  conj_tac
  >- (irule alloca_safe_access_empty_pv >>
      simp[pointer_derived_vars_empty]) >>
  simp[ptrs_in_alloca_bounds_def, pointer_derived_vars_empty,
       pred_setTheory.NOT_IN_EMPTY]
QED

Triviality cex2_all_dead_stores:
  all_dead_stores {0} (cfg_analyze cex2_fn) FEMPTY
    (bp_analyze (cfg_analyze cex2_fn) cex2_fn) AddrSp_Memory cex2_fn
Proof
  simp[all_dead_stores_def] >>
  qexistsl [`EL 0 cex2_fn.fn_blocks`, `0:num`] >>
  simp[cex2_bp_analyze] >>
  rpt (conj_tac >- (EVAL_TAC >> simp[w2n_100_256, w2n_32_256] >> NO_TAC)) >>
  (* the size conjunct: simp turns w2n 32w <> 0 into a word disequation first *)
  conj_tac >- (EVAL_TAC >> rewrite_tac[w2n_32_256] >> simp[]) >>
  rpt (conj_tac >- (EVAL_TAC >> simp[w2n_100_256, w2n_32_256] >> NO_TAC)) >>
  CCONTR_TAC >>
  pop_assum (ASSUME_TAC o BETA_RULE o
             REWRITE_RULE[dse_mem_def_live_def, LET_THM]) >>
  pop_assum DISJ_CASES_TAC >- (
    pop_assum strip_assume_tac >>
    `LENGTH (HD cex2_fn.fn_blocks).bb_instructions = 2` by EVAL_TAC >>
    Cases_on `j` >- decide_tac >>
    Cases_on `n` >- (
      qpat_x_assum `dse_inst_reads_alias _ _ _ _ _ _` mp_tac >>
      EVAL_TAC) >>
    decide_tac) >>
  pop_assum strip_assume_tac >>
  `(HD cex2_fn.fn_blocks).bb_label = "A"` by EVAL_TAC >>
  qpat_x_assum `MEM _ (cfg_succs_of _ _)` mp_tac >>
  EVAL_TAC
QED

Triviality cex2_precondition:
  alloca_inv cex2_state /\
  alloca_safe_access cex2_fn (alloca_roots cex2_fn) cex2_state /\
  step_preserves_safety cex2_fn (alloca_roots cex2_fn) /\
  (!space fn'.
     all_dead_stores (cex2_analysis_fn space fn')
       (cfg_analyze fn') FEMPTY (bp_analyze (cfg_analyze fn') fn')
       space fn')
Proof
  conj_tac >- simp[cex2_alloca_inv] >>
  conj_tac >- (
    simp[cex2_alloca_roots_empty, alloca_safe_access_FEMPTY_allocas,
         cex2_state_def, init_venom_state_def, pointer_derived_vars_empty]) >>
  conj_tac >- simp[cex2_step_preserves_safety] >>
  rpt gen_tac >> Cases_on `space = AddrSp_Memory /\ fn' = cex2_fn` >- (
    simp[cex2_analysis_fn_def, cex2_all_dead_stores]) >>
  simp[cex2_analysis_fn_def] >>
  simp[all_dead_stores_def, pred_setTheory.NOT_IN_EMPTY]
QED

Triviality cex2_clear_nops[local]:
  clear_nops_function cex2_fn_trans = cex2_fn_clear
Proof
  EVAL_TAC
QED

Triviality cex2_run_clear_halts[local]:
  run_blocks 2 ARB cex2_fn_clear cex2_state =
  Halt (cex2_state with <|vs_halted := T; vs_inst_idx := 0|>)
Proof
  simp[Once run_blocks_def, cex2_fn_clear_def, mk_raw_function_def,
       cex2_state_def,
       lookup_block_def] >>
  EVAL_TAC
QED

Triviality cex2_iterate_step[local]:
  dse_iterate (cex2_analysis_fn AddrSp_Memory) AddrSp_Memory cex2_fn =
  SOME cex2_fn_trans
Proof
  simp[dse_iterate_def] >>
  once_rewrite_tac[OWHILE_THM] >>
  simp[cex2_analysis_fn_def] >>
  rewrite_tac[cex2_trans_eq] >> EVAL_TAC >>
  once_rewrite_tac[OWHILE_THM] >>
  simp[cex2_analysis_fn_def, cex2_fn_trans_def, mk_raw_function_def]
QED

(* Error asymmetry: dead store with undefined operand errors in original
   but NOP'd version halts cleanly. Preconditions (alloca_inv +
   alloca_safe_access + step_preserves_safety) are all vacuously true. *)
Theorem dse_function_space_correct_FALSE1:
  ~(!analysis_fn space fuel ctx fn s.
      alloca_inv s /\
      alloca_safe_access fn (alloca_roots fn) s /\
      step_preserves_safety fn (alloca_roots fn) /\
      (!space fn'.
        all_dead_stores (analysis_fn space fn')
          (cfg_analyze fn') FEMPTY (bp_analyze (cfg_analyze fn') fn')
          space fn') ==>
      lift_result (dse_equiv space) (dse_equiv space) (dse_equiv space)
        (run_blocks fuel ctx fn s)
        (run_blocks fuel ctx (dse_function_space analysis_fn space fn) s))
Proof
  simp[] >>
  qexistsl [`cex2_analysis_fn`, `AddrSp_Memory`, `2`, `ARB`,
            `cex2_fn`, `cex2_state`] >>
  strip_assume_tac cex2_precondition >>
  strip_assume_tac cex2_orig_errors >>
  `dse_function_space cex2_analysis_fn AddrSp_Memory cex2_fn =
   cex2_fn_clear` by (
    simp[dse_function_space_def, cex2_iterate_step, cex2_clear_nops]) >>
  strip_assume_tac cex2_run_clear_halts >>
  simp[cex2_orig_errors, lift_result_def]
QED
