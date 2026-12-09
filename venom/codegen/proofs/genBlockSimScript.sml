(*
 * Block and instruction simulation helpers
 *
 * Connects generate_block_plan to block_insts_sim:
 *   - FOLDL ↔ block_foldl equivalence
 *   - non_param_insts / get_params simplification
 *   - bb_well_formed derivation from codegen_ready_fn
 *   - Per-instruction Halt/Abort/OK simulation
 *   - clean_stack_plan simulation
 *)

Theory genBlockSim
Ancestors
  reorderPreparationProps fnPlanLineageReorder
  venomFnInstsProofs operandInventory codegenReadyCompute regularEmitSim regularPlanSim preparedPrefixSim generatedPrefixSim generatedReorderSim regularMemorySim regularPostfixSim reorderSpillFresh prefixSpillReplay deepDupCallerSim blockSimHelpers stackOpSim stackOpAsmSim planWf prefixExec prefixSim mixedPrefixSim planSim asmSem planExec codegenRel asmIR stackPlanGen stackPlanTypes stackModel stackPlanOps venomExecSemantics venomInstProofs1 venomState venomInst venomWf venomEffects list rich_list arithmetic indexedLists instSimHelpers opcodeClass strongPrefixSim reorderSim emitInputSim planAlign doSwapSim emitSim asmOpSim spillSim allocMono cleanOpsSim planSpillBounds contextCodegenRelProps
  asmRunBounded
  doDupModel doDupCorrect emitOperandSim singleInputSim inputPlanSim inputMaterialised reduceDepthSim reorderCheckedSim operandPreparationSim spillPlanSim spillWordBounds memoryReadRel logEmitSim
Libs
  BasicProvers

(* Eliminate LET-pair from theorems like reorder_plan_wf_len *)
val delet = CONV_RULE (DEPTH_CONV pairLib.GEN_BETA_CONV) o
            REWRITE_RULE [LET_THM];

(* ===== FOLDL ↔ block_foldl ===== *)

(* block_foldl propagates NONE *)
Theorem block_foldl_none[local,simp]:
  !pairs gen_plan. block_foldl gen_plan NONE pairs = NONE
Proof
  Induct >> simp[block_foldl_def] >>
  Cases >> simp[block_foldl_def]
QED

(* The FOLDL in generate_block_plan is exactly block_foldl *)
Theorem foldl_eq_block_foldl:
  !pairs gen_plan acc.
    FOLDL (\acc' (i,inst). case acc' of NONE => NONE | SOME (ops,ps) =>
      case gen_plan i inst ps of NONE => NONE | SOME (step_ops, ps') =>
        SOME (ops ++ step_ops, ps'))
    acc pairs = block_foldl gen_plan acc pairs
Proof
  Induct >> simp[block_foldl_def] >>
  rpt gen_tac >> PairCases_on `h` >> simp[block_foldl_def] >>
  Cases_on `acc` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  Cases_on `gen_plan h0 h1 x1` >> simp[] >>
  PairCases_on `x` >> simp[]
QED

(* ===== non_param_insts / get_params simplification ===== *)

(* When all instructions are non-parameters, non_param_insts is identity. *)
Theorem non_param_insts_all_neq:
  !bb. EVERY (\inst. ~is_param_opcode inst.inst_opcode) bb.bb_instructions ==>
       non_param_insts bb = bb.bb_instructions
Proof
  rpt strip_tac >> simp[non_param_insts_def] >>
  metis_tac[FILTER_EQ_ID]
QED

(* When the head instruction is not any parameter opcode, get_params is empty. *)
Theorem get_params_nil_hd:
  !inst rest. ~is_param_opcode inst.inst_opcode ==>
              get_params (inst :: rest) = []
Proof
  rpt strip_tac >> simp[get_params_def]
QED

(* When all instructions are non-parameters, get_params returns empty. *)
Theorem get_params_nil:
  !insts. insts <> [] /\
          EVERY (\inst. ~is_param_opcode inst.inst_opcode) insts ==>
          get_params insts = []
Proof
  Cases >> simp[] >> rpt strip_tac >>
  fs[] >> simp[get_params_def]
QED

(* ===== bb_well_formed from codegen_ready_fn ===== *)

Theorem bb_well_formed_from_ready:
  !fn bb. codegen_ready_fn fn /\ MEM bb fn.fn_blocks ==>
          bb_well_formed bb
Proof
  rpt strip_tac >>
  fs[codegen_ready_fn_def, wf_function_def] >>
  res_tac
QED

Theorem codegen_ready_inst_outputs_distinct:
  !fn inst.
    codegen_ready_fn fn /\ MEM inst (fn_insts fn) ==>
    ALL_DISTINCT inst.inst_outputs
Proof
  rpt strip_tac >>
  fs[codegen_ready_fn_def, ssa_form_def] >>
  metis_tac[all_distinct_flat_map_member]
QED

Theorem codegen_ready_bump_outputs_distinct:
  !fn inst ptr_out next_out.
    codegen_ready_fn fn /\ MEM inst (fn_insts fn) /\
    inst.inst_outputs = [ptr_out; next_out] ==>
    ptr_out <> next_out
Proof
  rpt strip_tac >>
  drule_all codegen_ready_inst_outputs_distinct >>
  gvs[]
QED
(* ===== Plan decomposition for terminal opcodes ===== *)

(* When venom_to_evm_name maps to SOME name and outputs = [],
   the regular plan ends with [SOEmit name].
   This is the key structural lemma for terminal simulation. *)

Theorem regular_plan_emit_decompose:
  !liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps name.
    venom_to_evm_name inst.inst_opcode = SOME name /\
    inst.inst_outputs = [] ==>
    ?prefix_ops ps_out.
      generate_regular_inst_plan liveness dfg cfg fn inst
        next_liveness is_halting next_is_term bb_label ps =
      (prefix_ops ++ [SOEmit name], ps_out)
Proof
  rpt strip_tac >>
  simp[generate_regular_inst_plan_def] >>
  pairarg_tac >> simp[] >>
  Cases_on `inst.inst_opcode = JMP` >- fs[venom_to_evm_name_def] >>
  simp[] >>
  pairarg_tac >> simp[] >>
  pairarg_tac >> simp[] >>
  (* At this point goal has:
     (λ(emit_ops,ps7). (input_ops ++ reorder_ops ++ emit_ops, ...))
       (generate_emit_ops inst log_topic_count ps_modified)
     Rewrite generate_emit_ops using the SOME name assumption *)
  `!ltc ps_arg. generate_emit_ops inst ltc ps_arg =
                ([SOEmit name], ps_arg)` by simp[generate_emit_ops_some] >>
  simp[] >>
  qpat_x_assum `!ltc ps_arg. generate_emit_ops inst ltc ps_arg = _`
    (fn th => qpat_x_assum `generate_emit_ops inst _ _ = (emit_ops,ps7)`
      (fn eq => assume_tac (REWRITE_RULE [th] eq))) >>
  gvs[] >>
  qexists_tac `input_ops ++ reorder_ops` >> simp[]
QED

(* General decomposition: ops = prefix ++ [SOEmit name] ++ postfix.
   Works for ALL instructions with venom_to_evm_name = SOME name,
   regardless of inst_outputs.
   Subsumes regular_plan_emit_decompose (where postfix = []). *)
Theorem regular_plan_full_decompose:
  !liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps name.
    venom_to_evm_name inst.inst_opcode = SOME name ==>
    ?prefix_ops postfix_ops ps_out.
      generate_regular_inst_plan liveness dfg cfg fn inst
        next_liveness is_halting next_is_term bb_label ps =
      (prefix_ops ++ [SOEmit name] ++ postfix_ops, ps_out) /\
      EVERY is_prefix_op postfix_ops
Proof
  rpt strip_tac >>
  simp[generate_regular_inst_plan_def] >>
  pairarg_tac >> simp[] >>
  Cases_on `inst.inst_opcode = JMP` >- fs[venom_to_evm_name_def] >>
  simp[] >>
  pairarg_tac >> simp[] >>
  pairarg_tac >> simp[] >>
  `!ltc ps_arg. generate_emit_ops inst ltc ps_arg =
                ([SOEmit name], ps_arg)` by simp[generate_emit_ops_some] >>
  qpat_x_assum `!ltc ps_arg. generate_emit_ops inst ltc ps_arg = _`
    (fn th => qpat_x_assum `generate_emit_ops inst _ _ = (emit_ops,ps7)`
      (fn eq => assume_tac (REWRITE_RULE [th] eq))) >>
  fs[pairTheory.PAIR_EQ] >>
  Cases_on `inst.inst_outputs = []`
  >- (
    simp[] >>
    Q.EXISTS_TAC `input_ops ++ reorder_ops` >>
    Q.EXISTS_TAC `[]` >> simp[]
  )
  >>
  simp[] >>
  pairarg_tac >> simp[] >>
  pairarg_tac >> simp[] >>
  Q.EXISTS_TAC `input_ops ++ reorder_ops` >>
  Q.EXISTS_TAC `pop_ops ++ opt_ops` >>
  simp[] >>
  suspend "prefix_op_goal"
QED

Resume regular_plan_full_decompose[prefix_op_goal]:
  conj_tac
  >- suspend "pop_part"
  >> suspend "opt_part"
QED

Resume regular_plan_full_decompose[pop_part]:
  pop_assum kall_tac >>
  pop_assum mp_tac >> IF_CASES_TAC >> simp[] >> strip_tac >> gvs[] >>
  imp_res_tac popmany_plan_prefix_op
QED

Resume regular_plan_full_decompose[opt_part]:
  pop_assum mp_tac >> IF_CASES_TAC >> simp[] >> strip_tac >> gvs[] >>
  imp_res_tac optimistic_swap_plan_prefix_op
QED

Finalise regular_plan_full_decompose

(* Plan decomposition for non-commutative, output-free, non-JMP instructions.
   Covers ASSERT, ASSERT_UNREACHABLE, and other non-commutative opcodes
   where venom_to_evm_name may be NONE. *)
Theorem regular_plan_noncomm_prefix_split:
  !liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps ops ps_out lo.
    generate_regular_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps = (ops, ps_out) /\
    inst.inst_outputs = [] /\
    inst.inst_opcode <> JMP /\
    inst.inst_opcode <> INVOKE /\
    ~is_commutative inst.inst_opcode /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) ==>
    ?prefix_ops emit_ops.
      ops = prefix_ops ++ emit_ops /\
      prefix_wf lo (LENGTH ps.ps_stack) prefix_ops /\
      EVERY is_prefix_op prefix_ops
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `generate_regular_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_regular_inst_plan_def, LET_THM] >>
  rpt (pairarg_tac >> simp[]) >>
  strip_tac >> gvs[] >>
  Q.EXISTS_TAC `input_ops ++ reorder_ops` >>
  Q.EXISTS_TAC `emit_ops` >> simp[] >>
  (* Get prefix_wf for input_ops from emit_input_plan_wf_len *)
  qspecl_then [`compute_operands inst`, `inst.inst_opcode`,
               `next_liveness`, `ps`, `lo`]
    mp_tac emit_input_plan_wf_len >>
  (impl_tac >- gvs[]) >>
  (impl_tac >- gvs[]) >> strip_tac >>
  (* Get prefix_wf for reorder_ops from reorder_plan_wf_len *)
  qspecl_then [`dfg`, `compute_operands inst`, `ps1`, `lo`]
    mp_tac (REWRITE_RULE [LET_THM] reorder_plan_wf_len) >>
  (impl_tac >- gvs[]) >>
  disch_then (strip_assume_tac o REWRITE_RULE [pairTheory.PAIR]) >> gvs[] >>
  (* Combine: prefix_wf(input_ops) + prefix_wf(reorder_ops) => prefix_wf(input_ops ++ reorder_ops) *)
  conj_tac
  >- (
    qspecl_then [`input_ops`, `reorder_ops`, `lo`,
                 `LENGTH ps.ps_stack`]
      mp_tac prefix_wf_append >>
    (impl_tac >- gvs[]) >> simp[]
  )
  >>
  imp_res_tac prefix_wf_every_prefix_op >> gvs[]
QED

Theorem assert_plan_decompose:
  !liveness dfg cfg fn inst nl ih nt bb ps ops ps' cond.
    inst.inst_opcode = ASSERT /\ inst_wf inst /\
    inst.inst_operands = [cond] /\
    generate_inst_plan liveness dfg cfg fn inst nl ih nt bb ps =
      SOME (ops, ps') ==>
    inst.inst_outputs = [] /\ compute_operands inst = [cond] /\
    ?inp p1 reo p2.
      emit_input_plan ASSERT [cond] nl ps = (inp,p1) /\
      reorder_plan dfg [cond] p1 = (reo,p2) /\
      ops = inp ++ reo ++
        [SOEmit "ISZERO"; SOPushLabel "revert"; SOEmit "JUMPI"] /\
      ps' = release_dead_spills nl
        (p2 with ps_stack := stack_pop 1 p2.ps_stack)
Proof
  rpt gen_tac >> strip_tac >>
  `inst.inst_outputs = []` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_opcode` >> fs[]) >>
  `compute_operands inst = [cond]` by
    simp[compute_operands_def, python_stack_operands_def,
         ir_specific_operand_order_def] >>
  simp[] >>
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_inst_plan_def, generate_regular_inst_plan_def,
       is_pre_codegen_opcode_def, is_commutative_def, is_param_opcode_def,
       is_unlowered_fmp_opcode_def, is_unlowered_internal_call_opcode_def,
       LET_THM] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
  simp[generate_emit_ops_def, venom_to_evm_name_def, LET_THM] >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem assert_unreachable_plan_decompose:
  !liveness dfg cfg fn inst nl ih nt bb ps ops ps' cond.
    inst.inst_opcode = ASSERT_UNREACHABLE /\ inst_wf inst /\
    inst.inst_operands = [cond] /\
    generate_inst_plan liveness dfg cfg fn inst nl ih nt bb ps =
      SOME (ops, ps') ==>
    inst.inst_outputs = [] /\ compute_operands inst = [cond] /\
    ?inp p1 reo p2 lbl p3.
      emit_input_plan ASSERT_UNREACHABLE [cond] nl ps = (inp,p1) /\
      reorder_plan dfg [cond] p1 = (reo,p2) /\
      fresh_label "reachable"
        (p2 with ps_stack := stack_pop 1 p2.ps_stack) = (lbl,p3) /\
      ops = inp ++ reo ++
        [SOPushLabel lbl; SOEmit "JUMPI"; SOEmit "INVALID"; SOLabel lbl] /\
      ps' = release_dead_spills nl p3
Proof
  rpt gen_tac >> strip_tac >>
  `inst.inst_outputs = []` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_opcode` >> fs[]) >>
  `compute_operands inst = [cond]` by
    simp[compute_operands_def, python_stack_operands_def,
         ir_specific_operand_order_def] >>
  simp[] >>
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_inst_plan_def, generate_regular_inst_plan_def,
       is_pre_codegen_opcode_def, is_commutative_def, is_param_opcode_def,
       is_unlowered_fmp_opcode_def, is_unlowered_internal_call_opcode_def,
       LET_THM] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
  simp[generate_emit_ops_def, venom_to_evm_name_def, LET_THM] >>
  rename1 `reorder_plan dfg [cond] _ = (_,prepared)` >>
  Cases_on `fresh_label "reachable"
    (prepared with ps_stack := stack_pop 1 prepared.ps_stack)` >>
  simp[] >> strip_tac >> gvs[] >> metis_tac[]
QED

(* ===== Per-instruction step_inst result helpers ===== *)

(* NOP always returns OK *)
Theorem step_inst_nop_ok:
  !fuel ctx inst vs.
    inst.inst_opcode = NOP ==> step_inst fuel ctx inst vs = OK vs
Proof
  rpt strip_tac >>
  `inst = inst with inst_opcode := NOP`
    by simp[instruction_component_equality] >>
  pop_assum SUBST1_TAC >> EVAL_TAC
QED

(* STOP always returns Halt *)
Theorem step_inst_stop_halt[local]:
  !fuel ctx inst vs.
    inst.inst_opcode = STOP ==>
    step_inst fuel ctx inst vs = Halt (halt_state (vs with vs_returndata := []))
Proof
  rpt strip_tac >>
  `inst = inst with inst_opcode := STOP`
    by simp[instruction_component_equality] >>
  pop_assum SUBST1_TAC >> EVAL_TAC
QED

(* ===== Prefix execution helper ===== *)

(* Shared helper: when generate_regular_inst_plan produces prefix ++ [SOEmit name],
   executing the prefix from a venom_asm_rel state yields an intermediate
   AsmOK state with the terminal op ready and observable fields preserved.
   Used by all terminal simulation cases (STOP, RETURN, SELFDESTRUCT, REVERT). *)
Theorem prefix_exec_terminal:
  !prefix name lo o2pc prog st ps vs.
    prefix_wf lo (LENGTH ps.ps_stack) prefix /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp prefix ++ [AsmOp name]) ==>
    ?st'.
      asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp prefix)) st = AsmOK st' /\
      asm_block_at prog st'.as_pc [AsmOp name] /\
      venom_asm_terminal_rel vs st'
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `prefix`
  >- (
    (* Empty prefix: 0 steps, st' = st *)
    qexists_tac `st` >>
    gvs[execute_plan_def, Once asm_steps_def] >>
    imp_res_tac venom_asm_rel_implies_terminal
  ) >>
  (* Non-empty prefix *)
  rename1 `h::t` >>
  SUBGOAL_THEN ``LENGTH (st:asm_state).as_stack = LENGTH ps.ps_stack``
    STRIP_ASSUME_TAC
  >- (fs[venom_asm_rel_def] >> imp_res_tac plan_stack_rel_length >> fs[]) >>
  (* Split asm_block_at — keep execute_plan initial_fmp form *)
  qpat_x_assum `asm_block_at _ _ (execute_plan initial_fmp _ ++ _)` mp_tac >>
  REWRITE_TAC[asm_block_at_append, execute_plan_def] >>
  REWRITE_TAC[GSYM execute_plan_def] >> strip_tac >>
  (* Derive EVERY AFTER asm_block_at split to avoid decomposition *)
  drule_then assume_tac prefix_wf_every_prefix_op >>
  (* Apply prefix_sim — specialize o2pc before extracting st' *)
  drule_all (REWRITE_RULE [GSYM execute_plan_def] prefix_sim) >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  qexists_tac `st'` >>
  conj_tac >- ASM_REWRITE_TAC[] >>
  conj_tac >- (ASM_REWRITE_TAC[]) >>
  fs[venom_asm_terminal_rel_def, venom_asm_rel_def]
QED

(* ===== Prefix decomposition (reusable core) ===== *)

(* gen_inst_prefix_decompose: For a non-INVOKE terminal opcode with
   venom_to_evm_name = SOME name and inst_outputs = [],
   extracts the prefix from generate_inst_plan, establishes prefix_wf,
   and converts execute_plan initial_fmp to prefix ++ [AsmOp name].

   This is THE reusable decomposition for all terminal simulation cases.
   Callers choose their own prefix execution lemma:
   - prefix_exec_terminal (weak: venom_asm_terminal_rel)
   - mixed_prefix_venom_asm_rel (strong: full venom_asm_rel) *)
Theorem gen_inst_prefix_decompose:
  !liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps ops ps' name label_offsets.
    ~is_param_opcode inst.inst_opcode /\
    ~is_pre_codegen_opcode inst.inst_opcode /\
    inst.inst_opcode <> PHI /\
    inst.inst_opcode <> OFFSET /\
    inst.inst_opcode <> NOP /\
    inst.inst_opcode <> INVOKE /\
    venom_to_evm_name inst.inst_opcode = SOME name /\
    inst.inst_outputs = [] /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP label_offsets l)) /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') ==>
    ?prefix_ops.
      ops = prefix_ops ++ [SOEmit name] /\
      prefix_wf label_offsets (LENGTH ps.ps_stack) prefix_ops /\
      execute_plan initial_fmp ops = execute_plan initial_fmp prefix_ops ++ [AsmOp name]
Proof
  rpt gen_tac >> strip_tac >>
  (* generate_inst_plan -> generate_regular_inst_plan *)
  `generate_regular_inst_plan liveness dfg cfg fn inst
     next_liveness is_halting next_is_term bb_label ps = (ops, ps')` by
    (qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[generate_inst_plan_def]) >>
  (* regular_plan_emit_decompose *)
  `?prefix_ops ps_out.
     generate_regular_inst_plan liveness dfg cfg fn inst
       next_liveness is_halting next_is_term bb_label ps =
       (prefix_ops ++ [SOEmit name], ps_out)` by
    metis_tac[regular_plan_emit_decompose] >>
  `ops = prefix_ops ++ [SOEmit name] /\ ps' = ps_out` by
    (qpat_x_assum `_ = (ops, ps')` mp_tac >>
     qpat_x_assum `_ = (prefix_ops ++ _, _)` (fn th => REWRITE_TAC[th]) >>
     strip_tac >> gvs[]) >>
  gvs[] >>
  conj_tac
  >- (qspecl_then [`liveness`, `dfg`, `cfg`, `fn`, `inst`,
       `next_liveness`, `is_halting`, `next_is_term`, `bb_label`,
       `ps`, `prefix_ops`, `[]`, `name`, `ps'`, `label_offsets`]
       mp_tac regular_plan_prefix_wf_gen >>
     ASM_REWRITE_TAC[APPEND_NIL] >> metis_tac[])
  >- simp[execute_plan_append, execute_plan_def, exec_stack_op_def]
QED

(* ===== Unified terminal setup ===== *)

(* gen_inst_terminal_setup: Uses gen_inst_prefix_decompose + prefix_exec_terminal
   to produce an intermediate AsmOK state with the terminal op ready.
   Provides venom_asm_terminal_rel (sufficient for STOP/INVALID). *)
Theorem gen_inst_terminal_setup:
  !fuel ctx label_offsets offset_to_pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps vs as ops ps' name.
    ~is_param_opcode inst.inst_opcode /\
    ~is_pre_codegen_opcode inst.inst_opcode /\
    inst.inst_opcode <> PHI /\
    inst.inst_opcode <> OFFSET /\
    inst.inst_opcode <> NOP /\
    inst.inst_opcode <> INVOKE /\
    venom_to_evm_name inst.inst_opcode = SOME name /\
    inst.inst_outputs = [] /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP label_offsets l)) /\
    venom_asm_rel label_offsets ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    ?st'.
      asm_steps label_offsets offset_to_pc prog
        (LENGTH (execute_plan initial_fmp ops) - 1) as = AsmOK st' /\
      asm_block_at prog st'.as_pc [AsmOp name] /\
      venom_asm_terminal_rel vs st'
Proof
  rpt gen_tac >> strip_tac >>
  drule_all gen_inst_prefix_decompose >>
  disch_then (qspec_then `initial_fmp` strip_assume_tac) >> gvs[] >>
  qspecl_then [`prefix_ops`, `name`, `label_offsets`, `offset_to_pc`,
    `prog`, `as`, `ps`, `vs`] mp_tac prefix_exec_terminal >>
  (impl_tac >- (fs[asm_block_at_append] >> ASM_REWRITE_TAC[])) >>
  strip_tac >>
  qexists_tac `st'` >>
  `LENGTH (execute_plan initial_fmp prefix_ops ++ [AsmOp name]) - 1 =
   LENGTH (execute_plan initial_fmp prefix_ops)` by simp[] >>
  gvs[]
QED

(* gen_inst_terminal_setup_strong: Like gen_inst_terminal_setup but
   provides full venom_asm_rel (not just terminal_rel).
   Needed by RETURN/REVERT/SELFDESTRUCT which access stack values.
   Extra precondition: prefix_spill_wf initial_fmp (on FRONT ops). *)
Theorem gen_inst_terminal_setup_strong:
  !fuel ctx label_offsets offset_to_pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps vs as ops ps' name.
    ~is_param_opcode inst.inst_opcode /\
    ~is_pre_codegen_opcode inst.inst_opcode /\
    inst.inst_opcode <> PHI /\
    inst.inst_opcode <> OFFSET /\
    inst.inst_opcode <> NOP /\
    inst.inst_opcode <> INVOKE /\
    venom_to_evm_name inst.inst_opcode = SOME name /\
    inst.inst_outputs = [] /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP label_offsets l)) /\
    prefix_spill_wf initial_fmp label_offsets (FRONT ops) ps /\
    venom_asm_rel label_offsets ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    ?st' prefix_ops.
      asm_steps label_offsets offset_to_pc prog
        (LENGTH (execute_plan initial_fmp ops) - 1) as = AsmOK st' /\
      asm_block_at prog st'.as_pc [AsmOp name] /\
      ops = prefix_ops ++ [SOEmit name] /\
      prefix_wf label_offsets (LENGTH ps.ps_stack) prefix_ops /\
      venom_asm_rel label_offsets
        (apply_prefix_ops initial_fmp label_offsets prefix_ops ps) vs st'
Proof
  rpt gen_tac >> strip_tac >>
  drule_all gen_inst_prefix_decompose >>
  disch_then (qspec_then `initial_fmp` strip_assume_tac) >> gvs[] >>
  (* Derive prefix_spill_wf initial_fmp for prefix_ops from FRONT ops hypothesis *)
  qpat_x_assum `prefix_spill_wf initial_fmp _ (FRONT _) _` mp_tac >>
  simp[FRONT_APPEND_NOT_NIL] >> strip_tac >>
  (* Use prefix_exec_terminal FIRST (needs combined asm_block_at) *)
  mp_tac prefix_exec_terminal >>
  disch_then (qspecl_then [`prefix_ops`, `name`, `label_offsets`,
    `offset_to_pc`, `prog`, `as`, `ps`, `vs`] mp_tac) >>
  (impl_tac >- ASM_REWRITE_TAC[]) >>
  strip_tac >>
  qexists_tac `st'` >> ASM_REWRITE_TAC[] >>
  (* Derive venom_asm_rel via mixed_prefix *)
  drule_then assume_tac prefix_wf_every_prefix_op >>
  (* Split asm_block_at for prefix alone *)
  qpat_x_assum `asm_block_at _ _ (execute_plan initial_fmp _ ++ _)` mp_tac >>
  REWRITE_TAC[asm_block_at_append, execute_plan_def] >>
  REWRITE_TAC[GSYM execute_plan_def] >> strip_tac >>
  mp_tac mixed_prefix_venom_asm_rel >>
  disch_then (qspecl_then [`prefix_ops`, `initial_fmp`, `label_offsets`, `offset_to_pc`,
    `prog`, `ps`, `vs`, `as`] mp_tac) >>
  (impl_tac >- ASM_REWRITE_TAC[]) >>
  strip_tac >>
  (* Both give asm_steps ... = AsmOK _, so states equal *)
  gvs[]
QED

(* prefix_spill_wf initial_fmp for a prefix of a spill-safe sequence *)
Theorem prefix_spill_wf_prefix:
  !xs ys lo ps. prefix_spill_wf initial_fmp lo (xs ++ ys) ps ==> prefix_spill_wf initial_fmp lo xs ps
Proof
  Induct >> simp[prefix_spill_wf_def] >> rpt strip_tac >> gvs[] >>
  first_x_assum irule >> metis_tac[]
QED

Theorem prefix_spill_wf_front_prefix:
  !prefix_ops emit_ops lo ps.
    emit_ops <> [] /\
    prefix_spill_wf initial_fmp lo (FRONT (prefix_ops ++ emit_ops)) ps ==>
    prefix_spill_wf initial_fmp lo prefix_ops ps
Proof
  rpt strip_tac >>
  qpat_x_assum `prefix_spill_wf initial_fmp _ (FRONT _) _` mp_tac >>
  simp[FRONT_APPEND_NOT_NIL] >>
  metis_tac[prefix_spill_wf_prefix]
QED

(* prefix_sim: Given prefix_ops that are well-formed prefix operations,
   execute them preserving venom_asm_rel and splitting asm_block_at.
   Caller provides prefix_ops/emit_ops decomposition and emit_ops <> []. *)
Theorem prefix_sim:
  !label_offsets offset_to_pc prog ps vs as prefix_ops emit_ops.
    prefix_wf label_offsets (LENGTH ps.ps_stack) prefix_ops /\
    EVERY is_prefix_op prefix_ops /\
    emit_ops <> [] /\
    prefix_spill_wf initial_fmp label_offsets (FRONT (prefix_ops ++ emit_ops)) ps /\
    venom_asm_rel label_offsets ps vs as /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp (prefix_ops ++ emit_ops)) ==>
    ?st_mid.
      asm_steps label_offsets offset_to_pc prog
        (LENGTH (execute_plan initial_fmp prefix_ops)) as = AsmOK st_mid /\
      venom_asm_rel label_offsets
        (apply_prefix_ops initial_fmp label_offsets prefix_ops ps) vs st_mid /\
      asm_block_at prog st_mid.as_pc (execute_plan initial_fmp emit_ops) /\
      st_mid.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp prefix_ops) /\
      LENGTH st_mid.as_stack =
        prefix_end_len label_offsets (LENGTH ps.ps_stack) prefix_ops
Proof
  rpt gen_tac >> strip_tac >>
  (* Get prefix_spill_wf initial_fmp for prefix_ops from FRONT(prefix_ops ++ emit_ops) *)
  `prefix_spill_wf initial_fmp label_offsets prefix_ops ps` by (
    qpat_x_assum `prefix_spill_wf initial_fmp _ (FRONT _) _` mp_tac >>
    simp[FRONT_APPEND_NOT_NIL] >>
    metis_tac[prefix_spill_wf_prefix]
  ) >>
  (* Split asm_block_at *)
  qpat_x_assum `asm_block_at _ _ (execute_plan initial_fmp (_ ++ _))` mp_tac >>
  REWRITE_TAC[execute_plan_append, asm_block_at_append] >> strip_tac >>
  (* Run prefix via mixed_prefix_venom_asm_rel *)
  mp_tac mixed_prefix_venom_asm_rel >>
  disch_then (qspecl_then [`prefix_ops`, `initial_fmp`, `label_offsets`, `offset_to_pc`,
    `prog`, `ps`, `vs`, `as`] mp_tac) >>
  (impl_tac >- ASM_REWRITE_TAC[]) >>
  strip_tac >> Q.EXISTS_TAC `st'` >> gvs[] >>
  (* LENGTH via prefixExecTheory.prefix_sim *)
  `LENGTH as.as_stack = LENGTH ps.ps_stack` by (
    qpat_x_assum `venom_asm_rel _ ps _ as` mp_tac >>
    rewrite_tac[venom_asm_rel_def] >> strip_tac >>
    imp_res_tac plan_stack_rel_length >> simp[]) >>
  qspecl_then [`prefix_ops`, `initial_fmp`, `label_offsets`, `offset_to_pc`, `prog`,
    `as`, `LENGTH ps.ps_stack`] mp_tac prefixExecTheory.prefix_sim >>
  simp[GSYM execute_plan_def]
QED

(* ===== Terminal step with returndata clearing ===== *)

(* STOP: AsmHalt, both sides clear returndata *)
Theorem terminal_stop_step:
  !lo o2pc prog st vs.
    asm_block_at prog st.as_pc [AsmOp "STOP"] /\
    venom_asm_terminal_rel vs st ==>
    ?st'.
      asm_steps lo o2pc prog 1 st = AsmHalt st' /\
      venom_asm_terminal_rel (halt_state (vs with vs_returndata := [])) st'
Proof
  rpt strip_tac >>
  `1 = SUC 0` by simp[] >> pop_assum SUBST1_TAC >>
  simp[Once asm_steps_def, asm_steps_def] >>
  fs[asm_block_at_def] >>
  qexists_tac `st with as_returndata := []` >>
  simp[asm_step_stop] >>
  fs[venom_asm_terminal_rel_def, halt_state_def, set_returndata_def]
QED

(* INVALID: AsmFault, both sides clear returndata *)
Theorem terminal_invalid_step:
  !lo o2pc prog st vs.
    asm_block_at prog st.as_pc [AsmOp "INVALID"] /\
    venom_asm_terminal_rel vs st ==>
    ?st'.
      asm_steps lo o2pc prog 1 st = AsmFault st' /\
      venom_asm_terminal_rel
        (vs with <| vs_returndata := []; vs_halted := T |>) st' /\
      create_safe_prefix lo o2pc prog 1 st
Proof
  rpt strip_tac >>
  `create_safe_prefix lo o2pc prog 1 st` by
    (irule asm_block_create_safe_prefix >> goal_assum (drule_at Any) >>
     simp[create_safe_def]) >>
  `1 = SUC 0` by simp[] >> pop_assum SUBST1_TAC >>
  simp[Once asm_steps_def, asm_steps_def] >>
  fs[asm_block_at_def] >>
  qexists_tac `st with as_returndata := []` >>
  simp[asm_step_invalid] >>
  fs[venom_asm_terminal_rel_def]
QED

(* ===== step_inst decomposition for terminal opcodes ===== *)

(* What step_inst RETURN produces *)
Theorem step_inst_return_halt[local]:
  !fuel ctx inst vs vs'.
    inst.inst_opcode = RETURN /\
    step_inst fuel ctx inst vs = Halt vs' ==>
    ?off_op sz_op off_val sz_val.
      inst.inst_operands = [off_op; sz_op] /\
      eval_operand off_op vs = SOME off_val /\
      eval_operand sz_op vs = SOME sz_val /\
      vs' = halt_state (set_returndata
        (TAKE (w2n sz_val) (DROP (w2n off_val) vs.vs_memory ++
         REPLICATE (w2n sz_val) 0w)) vs)
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = Halt _` mp_tac >>
  simp[Once step_inst_def] >>
  Cases_on `is_terminator RETURN` >> simp[] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  qpat_x_assum `inst.inst_opcode = RETURN`
    (fn th => PURE_REWRITE_TAC[th]) >>
  every_case_tac >> gvs[halt_state_def, set_returndata_def]
QED

(* What step_inst REVERT produces *)
Theorem step_inst_revert_abort:
  !fuel ctx inst vs a vs'.
    inst.inst_opcode = REVERT /\
    step_inst fuel ctx inst vs = Abort a vs' ==>
    ?off_op sz_op off_val sz_val.
      inst.inst_operands = [off_op; sz_op] /\
      eval_operand off_op vs = SOME off_val /\
      eval_operand sz_op vs = SOME sz_val /\
      a = Revert_abort /\
      vs' = revert_state (set_returndata
        (TAKE (w2n sz_val) (DROP (w2n off_val) vs.vs_memory ++
         REPLICATE (w2n sz_val) 0w)) vs)
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = Abort _ _` mp_tac >>
  simp[Once step_inst_def] >>
  Cases_on `is_terminator REVERT` >> simp[] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  qpat_x_assum `inst.inst_opcode = REVERT`
    (fn th => PURE_REWRITE_TAC[th]) >>
  every_case_tac >> gvs[revert_state_def, set_returndata_def]
QED

(* What step_inst SELFDESTRUCT produces *)
Theorem step_inst_selfdestruct_halt[local]:
  !fuel ctx inst vs vs'.
    inst.inst_opcode = SELFDESTRUCT /\
    step_inst fuel ctx inst vs = Halt vs' ==>
    ?addr_op addr_val.
      ~vs.vs_call_ctx.cc_static /\
      inst.inst_operands = [addr_op] /\
      eval_operand addr_op vs = SOME addr_val /\
      vs' = halt_state (set_returndata [] (vs with <|
        vs_accounts :=
          (if vs.vs_call_ctx.cc_created_in_tx then
             update_account vs.vs_call_ctx.cc_address
               (lookup_account vs.vs_call_ctx.cc_address vs.vs_accounts with balance := 0)
           else I)
          (transfer_value vs.vs_call_ctx.cc_address (w2w addr_val)
            (lookup_account vs.vs_call_ctx.cc_address vs.vs_accounts).balance
            vs.vs_accounts);
        vs_pending_deletions := if vs.vs_call_ctx.cc_created_in_tx then
          vs.vs_call_ctx.cc_address :: vs.vs_pending_deletions
          else vs.vs_pending_deletions |>))
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = Halt _` mp_tac >>
  simp[Once step_inst_def] >>
  Cases_on `is_terminator SELFDESTRUCT` >> simp[] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  qpat_x_assum `inst.inst_opcode = SELFDESTRUCT`
    (fn th => PURE_REWRITE_TAC[th]) >>
  every_case_tac >>
  gvs[halt_state_def, set_returndata_def, LET_THM, eval_operands_def]
QED

(* What step_inst RETURNDATACOPY abort produces *)
Theorem step_inst_returndatacopy_abort:
  !fuel ctx inst vs a vs'.
    inst.inst_opcode = RETURNDATACOPY /\
    step_inst fuel ctx inst vs = Abort a vs' ==>
    ?dest_op src_op sz_op dest_val src_val sz_val.
      inst.inst_operands = [dest_op; src_op; sz_op] /\
      eval_operand dest_op vs = SOME dest_val /\
      eval_operand src_op vs = SOME src_val /\
      eval_operand sz_op vs = SOME sz_val /\
      w2n src_val + w2n sz_val > LENGTH vs.vs_returndata /\
      a = ExHalt_abort /\
      vs' = halt_state (set_returndata [] vs)
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = Abort _ _` mp_tac >>
  simp[Once step_inst_def] >>
  Cases_on `is_terminator RETURNDATACOPY` >> simp[] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  qpat_x_assum `inst.inst_opcode = RETURNDATACOPY`
    (fn th => PURE_REWRITE_TAC[th]) >>
  every_case_tac >> gvs[halt_state_def, set_returndata_def] >>
  IF_CASES_TAC >> gvs[halt_state_def, set_returndata_def]
QED

(* What step_inst ASSERT_UNREACHABLE abort produces *)
Theorem step_inst_assert_unreachable_abort:
  !fuel ctx inst vs a vs'.
    inst.inst_opcode = ASSERT_UNREACHABLE /\
    step_inst fuel ctx inst vs = Abort a vs' ==>
    ?cond_op.
      inst.inst_operands = [cond_op] /\
      eval_operand cond_op vs = SOME 0w /\
      a = ExHalt_abort /\
      vs' = halt_state (set_returndata [] vs)
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = Abort _ _` mp_tac >>
  simp[Once step_inst_def] >>
  Cases_on `is_terminator ASSERT_UNREACHABLE` >> simp[] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  qpat_x_assum `inst.inst_opcode = ASSERT_UNREACHABLE`
    (fn th => PURE_REWRITE_TAC[th]) >>
  every_case_tac
QED

Theorem step_inst_assert_ok:
  !fuel ctx inst vs vs'.
    (inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE) /\
    step_inst fuel ctx inst vs = OK vs' ==>
    ?cond v. inst.inst_operands = [cond] /\
      eval_operand cond vs = SOME v /\ v <> 0w /\ vs' = vs
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[Once step_inst_def] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  simp[] >> every_case_tac >> gvs[]
QED

Theorem step_inst_assert_abort:
  !fuel ctx inst vs a vs'.
    inst.inst_opcode = ASSERT /\
    step_inst fuel ctx inst vs = Abort a vs' ==>
    ?cond. inst.inst_operands = [cond] /\
      eval_operand cond vs = SOME 0w /\ a = Revert_abort /\
      vs' = halt_state (set_returndata [] vs)
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = Abort _ _` mp_tac >>
  simp[Once step_inst_def] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  simp[] >> every_case_tac >>
  gvs[revert_state_def, halt_state_def]
QED

(* RETURNDATACOPY terminal fault step: OOB produces AsmFault *)
Theorem terminal_returndatacopy_fault_step:
  !lo o2pc prog st dest_val src_val sz_val rest_stk vs.
    asm_block_at prog st.as_pc [AsmOp "RETURNDATACOPY"] /\
    st.as_stack = dest_val :: src_val :: sz_val :: rest_stk /\
    venom_asm_terminal_rel vs st /\
    w2n src_val + w2n sz_val > LENGTH vs.vs_returndata ==>
    ?st'.
      asm_steps lo o2pc prog 1 st = AsmFault st' /\
      venom_asm_terminal_rel (halt_state (set_returndata [] vs)) st'
Proof
  rpt strip_tac >>
  SUBGOAL_THEN ``1 = SUC 0`` SUBST1_TAC THENL [simp[], ALL_TAC] >>
  simp[Once asm_steps_def, asm_steps_def] >>
  fs[asm_block_at_def] >>
  `st.as_returndata = vs.vs_returndata` by fs[venom_asm_terminal_rel_def] >>
  (* Reduce asm_step to AsmFault directly, then case wrapper trivializes *)
  `asm_step lo o2pc (AsmOp "RETURNDATACOPY") st =
   AsmFault (st with as_returndata := [])` by
    simp[asm_step_def, asm_step_op_def,
         asm_step_arith_def, asm_step_compare_def,
         asm_step_bitwise_def, asm_step_memory_def,
         asm_step_control_def, asm_step_extcall_def,
         asm_step_copy_def, asm_returndatacopy_def, LET_THM] >>
  simp[] >>
  fs[venom_asm_terminal_rel_def, halt_state_def, set_returndata_def]
QED

(* ===== Concrete asm_step equations for terminal opcodes ===== *)

(* Equation form of asm_step for RETURN (analogous to asm_step_stop) *)
Theorem asm_step_return_eq[local]:
  !lo o2pc st off sz rest.
    st.as_stack = off :: sz :: rest ==>
    asm_step lo o2pc (AsmOp "RETURN") st =
      AsmHalt (st with <| as_stack := rest;
                          as_returndata :=
                            TAKE (w2n sz) (DROP (w2n off)
                              (if w2n sz = 0 then st.as_memory
                               else asm_expand_memory (w2n off + w2n sz) st.as_memory));
                          as_memory :=
                            if w2n sz = 0 then st.as_memory
                            else asm_expand_memory (w2n off + w2n sz) st.as_memory |>)
Proof
  rpt strip_tac >>
  simp[asm_step_def, asm_step_op_def,
       asm_step_arith_def, asm_step_compare_def,
       asm_step_bitwise_def, asm_step_memory_def,
       asm_step_control_def, asm_return_op_def]
QED

(* Equation form of asm_step for REVERT *)
Theorem asm_step_revert_eq:
  !lo o2pc st off sz rest.
    st.as_stack = off :: sz :: rest ==>
    asm_step lo o2pc (AsmOp "REVERT") st =
      AsmRevert (st with <| as_stack := rest;
                             as_returndata :=
                               TAKE (w2n sz) (DROP (w2n off)
                                 (if w2n sz = 0 then st.as_memory
                                  else asm_expand_memory (w2n off + w2n sz) st.as_memory));
                             as_memory :=
                               if w2n sz = 0 then st.as_memory
                               else asm_expand_memory (w2n off + w2n sz) st.as_memory |>)
Proof
  rpt strip_tac >>
  simp[asm_step_def, asm_step_op_def,
       asm_step_arith_def, asm_step_compare_def,
       asm_step_bitwise_def, asm_step_memory_def,
       asm_step_control_def, asm_revert_op_def]
QED

(* ===== Terminal step lemmas for RETURN/REVERT/SELFDESTRUCT ===== *)

(* RETURN terminal step: reads offset+size from stack, sets returndata.
   The returndata agreement depends on memory_rel and the RETURN range
   being outside the spill region (implied by step_mem_safe on the
   input program). *)
Theorem terminal_return_step[local]:
  !lo o2pc prog st off_val sz_val rest_stk ps vs.
    asm_block_at prog st.as_pc [AsmOp "RETURN"] /\
    st.as_stack = off_val :: sz_val :: rest_stk /\
    memory_rel ps.ps_alloc vs.vs_memory st.as_memory /\
    venom_asm_terminal_rel vs st /\
    (* RETURN read range disjoint from spill region *)
    (!i. i < w2n sz_val ==>
      ~(ps.ps_alloc.sa_spill_base <= w2n off_val + i /\
        w2n off_val + i < ps.ps_alloc.sa_next_offset)) ==>
    ?st'.
      asm_steps lo o2pc prog 1 st = AsmHalt st' /\
      venom_asm_terminal_rel
        (halt_state (set_returndata
          (TAKE (w2n sz_val) (DROP (w2n off_val) vs.vs_memory ++
           REPLICATE (w2n sz_val) 0w)) vs)) st'
Proof
  rpt strip_tac >>
  SUBGOAL_THEN ``1 = SUC 0`` SUBST1_TAC THENL [simp[], ALL_TAC] >>
  simp[Once asm_steps_def, asm_steps_def] >>
  fs[asm_block_at_def] >>
  qpat_x_assum `st.as_stack = _` (fn th =>
    assume_tac th >>
    assume_tac (MATCH_MP asm_step_return_eq th)) >>
  simp[] >>
  fs[venom_asm_terminal_rel_def, halt_state_def, set_returndata_def] >>
  Cases_on `w2n sz_val = 0` >> gvs[] >>
  ONCE_REWRITE_TAC[EQ_SYM_EQ] >>
  match_mp_tac returndata_agree >>
  rpt strip_tac >>
  fs[memory_rel_def] >>
  first_x_assum match_mp_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[]
QED

(* REVERT terminal step: same structure as RETURN but produces AsmRevert *)
Theorem terminal_revert_step[local]:
  !lo o2pc prog st off_val sz_val rest_stk ps vs.
    asm_block_at prog st.as_pc [AsmOp "REVERT"] /\
    st.as_stack = off_val :: sz_val :: rest_stk /\
    memory_rel ps.ps_alloc vs.vs_memory st.as_memory /\
    venom_asm_terminal_rel vs st /\
    (* REVERT read range disjoint from spill region *)
    (!i. i < w2n sz_val ==>
      ~(ps.ps_alloc.sa_spill_base <= w2n off_val + i /\
        w2n off_val + i < ps.ps_alloc.sa_next_offset)) ==>
    ?st'.
      asm_steps lo o2pc prog 1 st = AsmRevert st' /\
      venom_asm_terminal_rel
        (revert_state (set_returndata
          (TAKE (w2n sz_val) (DROP (w2n off_val) vs.vs_memory ++
           REPLICATE (w2n sz_val) 0w)) vs)) st'
Proof
  rpt strip_tac >>
  SUBGOAL_THEN ``1 = SUC 0`` SUBST1_TAC THENL [simp[], ALL_TAC] >>
  simp[Once asm_steps_def, asm_steps_def] >>
  fs[asm_block_at_def] >>
  qpat_x_assum `st.as_stack = _` (fn th =>
    assume_tac th >>
    assume_tac (MATCH_MP asm_step_revert_eq th)) >>
  simp[] >>
  fs[venom_asm_terminal_rel_def, revert_state_def, set_returndata_def] >>
  Cases_on `w2n sz_val = 0` >> gvs[] >>
  ONCE_REWRITE_TAC[EQ_SYM_EQ] >>
  match_mp_tac returndata_agree >>
  rpt strip_tac >>
  fs[memory_rel_def] >>
  first_x_assum match_mp_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[]
QED

(* SELFDESTRUCT terminal step: pops address, transfers balance, clears output. *)
Theorem terminal_selfdestruct_step[local]:
  !lo o2pc prog st addr_val rest_stk vs.
    asm_block_at prog st.as_pc [AsmOp "SELFDESTRUCT"] /\
    st.as_stack = addr_val :: rest_stk /\
    venom_asm_terminal_rel vs st /\
    st.as_call_ctx = vs.vs_call_ctx /\ ~vs.vs_call_ctx.cc_static /\
    st.as_accounts = vs.vs_accounts ==>
    ?st'.
      asm_steps lo o2pc prog 1 st = AsmHalt st' /\
      venom_asm_terminal_rel
        (halt_state (set_returndata [] (vs with <|
          vs_accounts :=
            (if vs.vs_call_ctx.cc_created_in_tx then
               update_account vs.vs_call_ctx.cc_address
                 (lookup_account vs.vs_call_ctx.cc_address vs.vs_accounts with balance := 0)
             else I)
            (transfer_value vs.vs_call_ctx.cc_address (w2w addr_val)
              (lookup_account vs.vs_call_ctx.cc_address vs.vs_accounts).balance
              vs.vs_accounts);
          vs_pending_deletions := if vs.vs_call_ctx.cc_created_in_tx then
            vs.vs_call_ctx.cc_address :: vs.vs_pending_deletions
            else vs.vs_pending_deletions |>)))
        st'
Proof
  rpt strip_tac >>
  SUBGOAL_THEN ``1 = SUC 0`` SUBST1_TAC THENL [simp[], ALL_TAC] >>
  simp[Once asm_steps_def, asm_steps_def] >>
  fs[asm_block_at_def] >>
  REWRITE_TAC[stackOpAsmSimTheory.asm_step_selfdestruct,
              asm_selfdestruct_def] >>
  ASM_REWRITE_TAC[] >>
  fs[venom_asm_terminal_rel_def, halt_state_def, set_returndata_def, LET_THM,
     COND_RATOR]
QED

(* ===== Simple prefix_spill_wf initial_fmp ===== *)

(* All simple stack ops trivially satisfy prefix_spill_wf:
   spill_op_wf only has non-trivial conditions for SOSpill/SORestore,
   which are excluded by is_simple_stack_op. *)
Theorem simple_prefix_spill_wf[local]:
  !ops lo ps. EVERY is_simple_stack_op ops ==> prefix_spill_wf initial_fmp lo ops ps
Proof
  Induct >> simp[prefix_spill_wf_def] >> rpt strip_tac >>
  Cases_on `h` >> gvs[is_simple_stack_op_def, spill_op_wf_def] >>
  TRY (Cases_on `o'` >> gvs[is_simple_stack_op_def, spill_op_wf_def])
QED

(* ===== Generated plan-state well-formedness ===== *)

(* Consumer-facing generated-state invariant.  Range accounting is kept
   separate from the canonical allocator consistency and logical ownership
   properties needed by generated swaps. *)
Definition generated_plan_state_wf_def:
  generated_plan_state_wf base (ps : plan_state) <=>
    plan_slots_bounded base ps /\
    doSwapSim$spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
    ALL_DISTINCT ps.ps_stack /\
    DISJOINT (set ps.ps_stack) (FDOM ps.ps_spilled)
End

Theorem generated_plan_state_wf_residual_nil:
  !base ps.
    generated_plan_state_wf base ps ==>
    residual_budget_wf base [] ps
Proof
  rpt gen_tac >> simp[generated_plan_state_wf_def, residual_budget_wf_def] >>
  strip_tac >> conj_tac
  >- (gen_tac >> drule all_distinct_elem_count_le_one >>
      disch_then (qspec_then `op` mp_tac) >> simp[]) >>
  rpt strip_tac >>
  `op NOTIN set ps.ps_stack` by
    (fs[pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >> metis_tac[]) >>
  `~(LIST_ELEM_COUNT op ps.ps_stack > 0)` by
    metis_tac[LIST_ELEM_COUNT_MEM] >>
  decide_tac
QED

Theorem do_swap_generated_plan_state_wf:
  !base dist ps lo.
  generated_plan_state_wf base ps /\ dist < LENGTH ps.ps_stack /\
  prefix_spill_wf initial_fmp lo (FST (do_swap dist ps)) ps ==>
  generated_plan_state_wf base (SND (do_swap dist ps))
Proof
  qx_gen_tac `spill_base` >> qx_gen_tac `dist` >>
  qx_gen_tac `ps` >> qx_gen_tac `lo` >> strip_tac >>
  fs[generated_plan_state_wf_def] >>
  `plan_slots_bounded spill_base (SND (do_swap dist ps))` by (
    qspecl_then [`spill_base`, `dist`, `ps`, `FST (do_swap dist ps)`,
      `SND (do_swap dist ps)`] mp_tac do_swap_plan_slots_bounded >>
    simp[]) >>
  `doSwapSim$spill_alloc_layout_wf (SND (do_swap dist ps)).ps_alloc
       (SND (do_swap dist ps)).ps_spilled /\
   ALL_DISTINCT (SND (do_swap dist ps)).ps_stack /\
   DISJOINT (set (SND (do_swap dist ps)).ps_stack)
            (FDOM (SND (do_swap dist ps)).ps_spilled)` by (
    irule doSwapSimTheory.do_swap_structural_layout_wf >> simp[]) >>
  simp[generated_plan_state_wf_def]
QED

Theorem generated_plan_state_wf_push[local]:
  !base ps op.
    generated_plan_state_wf base ps /\
    ~MEM op ps.ps_stack /\ op NOTIN FDOM ps.ps_spilled ==>
    generated_plan_state_wf base
      (ps with ps_stack := stack_push op ps.ps_stack)
Proof
  simp[generated_plan_state_wf_def, stack_push_def, ALL_DISTINCT_SNOC,
       pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >>
  metis_tac[]
QED

Theorem generated_plan_state_wf_pop[local]:
  !base ps n.
    generated_plan_state_wf base ps ==>
    generated_plan_state_wf base
      (ps with ps_stack := stack_pop n ps.ps_stack)
Proof
  simp[generated_plan_state_wf_def, stack_pop_def] >>
  rpt strip_tac
  >- metis_tac[ALL_DISTINCT_TAKE]
  >> fs[pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >>
  gen_tac >>
  first_x_assum (qspec_then `x` mp_tac) >>
  `MEM x (TAKE (LENGTH ps.ps_stack - n) ps.ps_stack) ==>
   MEM x ps.ps_stack` by metis_tac[rich_listTheory.MEM_TAKE] >>
  metis_tac[]
QED

Theorem popmany_plan_top_two_generated_wf[local]:
  !base drop_a drop_b a b stk ps ops ps'.
    generated_plan_state_wf base ps /\
    ps.ps_stack = stk ++ [a; b] /\
    a <> b /\
    popmany_plan
      (if drop_a then a :: if drop_b then [b] else []
       else if drop_b then [b] else []) ps = (ops,ps') ==>
    generated_plan_state_wf base ps'
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `drop_a` >> Cases_on `drop_b` >>
  `generated_plan_state_wf base' (SND (do_swap 1 ps))` by
    (irule do_swap_generated_plan_state_wf >>
     gvs[] >>
     qexistsl [`initial_fmp`, `ARB`] >>
     irule simple_prefix_spill_wf >>
     simp[do_swap_def, is_simple_stack_op_def]) >>
  `generated_plan_state_wf base'
     ((SND (do_swap 1 ps)) with ps_stack :=
       stack_pop 1 (SND (do_swap 1 ps)).ps_stack)` by
    (irule generated_plan_state_wf_pop >> first_assum ACCEPT_TAC) >>
  gvs[popmany_plan_def, popmany_individual_def, is_contiguous_top_def,
      stack_get_depth_def, stack_find_def, do_swap_def, LET_THM,
      REVERSE_APPEND, stack_pop_def, TAKE_APPEND1, TAKE_APPEND2,
      sortingTheory.QSORT_DEF, sortingTheory.PARTITION_DEF,
      sortingTheory.PART_DEF] >>
  gvs[generated_plan_state_wf_def, stack_swap_def, ALL_DISTINCT_APPEND,
      pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >>
  gen_tac >>
  qpat_x_assum `!y. ~MEM y _ \/ y NOTIN _`
    (qspec_then `x` mp_tac) >>
  metis_tac[rich_listTheory.MEM_TAKE]
QED

Theorem generated_plan_state_wf_bump_outputs[local]:
  !spill_base ps ptr_out next_out.
    generated_plan_state_wf spill_base
      (ps with ps_stack := stack_pop 2 ps.ps_stack) /\
    ptr_out <> next_out /\
    ~MEM (Var ptr_out) ps.ps_stack /\
    ~MEM (Var next_out) ps.ps_stack /\
    Var ptr_out NOTIN FDOM ps.ps_spilled /\
    Var next_out NOTIN FDOM ps.ps_spilled ==>
    generated_plan_state_wf spill_base
      (ps with ps_stack :=
         stack_push (Var next_out)
           (stack_push (Var ptr_out) (stack_pop 2 ps.ps_stack)))
Proof
  rpt gen_tac >> strip_tac >>
  `generated_plan_state_wf spill_base
     (ps with ps_stack :=
        stack_push (Var ptr_out) (stack_pop 2 ps.ps_stack))` by
    (qspecl_then [`spill_base`,
       `ps with ps_stack := stack_pop 2 ps.ps_stack`, `Var ptr_out`]
       mp_tac generated_plan_state_wf_push >>
     simp[stack_pop_def] >> metis_tac[rich_listTheory.MEM_TAKE]) >>
  qspecl_then [`spill_base`,
    `ps with ps_stack :=
       stack_push (Var ptr_out) (stack_pop 2 ps.ps_stack)`, `Var next_out`]
    mp_tac generated_plan_state_wf_push >>
  simp[stack_push_def, stack_pop_def] >>
  metis_tac[rich_listTheory.MEM_TAKE]
QED

Theorem generated_plan_state_wf_release_dead_spills:
  !base next_liveness ps.
    generated_plan_state_wf base ps ==>
    generated_plan_state_wf base (release_dead_spills next_liveness ps)
Proof
  simp[generated_plan_state_wf_def] >> rpt strip_tac
  >- metis_tac[release_dead_spills_plan_slots_bounded]
  >- metis_tac[release_dead_spills_layout_wf]
  >- simp[release_dead_spills_def] >>
  fs[release_dead_spills_def, finite_mapTheory.FDOM_DRESTRICT,
     pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >>
  metis_tac[]
QED

(* ===== apply_prefix_ops initial_fmp field preservation ===== *)

(* ===== Per-instruction Halt simulation ===== *)

(* When step_inst returns Halt, the generated plan produces AsmHalt.
   This covers STOP, RETURN, SELFDESTRUCT, INVOKE opcodes. *)
Theorem gen_inst_halt_sim_reloc:
  !fuel ctx label_offsets offset_to_pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps vs as ops ps'.
    offset_to_pc = build_offset_to_pc prog /\
    codegen_ready_fn fn /\
    (* INVOKE runs the callee; its terminal cases are the function
       induction's, which has the callee's simulation as hypothesis. *)
    inst.inst_opcode <> INVOKE /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    ~is_param_opcode inst.inst_opcode /\
    (* EVM compatibility: pipeline obligation *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth: plan_state invariant *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Label resolution: pipeline obligation from compute_label_offsets *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP label_offsets l)) /\
    (* All AsmPushLabel in the executed plan have resolved labels.
       Covers fresh labels from generate_emit_ops (ASSERT/ASSERT_UNREACHABLE/INVOKE).
       Pipeline obligation: compute_label_offsets covers all labels in program. *)
    (!lbl. MEM (AsmPushLabel lbl) (execute_plan initial_fmp ops) ==>
           IS_SOME (FLOOKUP label_offsets lbl)) /\
    (* Provable from generate_inst_plan output (needs new lemma) *)
    prefix_spill_wf initial_fmp label_offsets (FRONT ops) ps /\
    (* After prefix execution, operand values are on the asm stack.
       Plan stacks are bottom-first while assembly stacks are top-first. *)
    (!st_mid. venom_asm_rel label_offsets
        (apply_prefix_ops initial_fmp label_offsets (FRONT ops) ps) vs st_mid ==>
      LENGTH (compute_operands inst) <= LENGTH st_mid.as_stack /\
      !i. i < LENGTH (compute_operands inst) ==>
        eval_operand (EL i (REVERSE (compute_operands inst))) vs =
          SOME (EL i st_mid.as_stack)) /\
    (* RETURN/REVERT: read range below fn_eom (outside spill region).
       Dischargeable: Vyper memory allocator keeps user data below fn_eom. *)
    (!off_v sz_v.
      (inst.inst_opcode = RETURN \/ inst.inst_opcode = REVERT) /\
      eval_operand (EL 0 inst.inst_operands) vs = SOME off_v /\
      eval_operand (EL 1 inst.inst_operands) vs = SOME sz_v ==>
      w2n off_v + w2n sz_v <= ps.ps_alloc.sa_spill_base) /\
    venom_asm_rel label_offsets ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = Halt vs' ==>
      ?n as'.
        asm_steps label_offsets offset_to_pc prog n as = AsmHalt as' /\
        venom_asm_terminal_rel vs' as'
Proof
  rpt strip_tac >>
  (* Keep the symbolic map context: operand resolution is explicit. *)
  qpat_x_assum `offset_to_pc = build_offset_to_pc prog` kall_tac >>
  (* Only STOP/RETURN/SINK/SELFDESTRUCT/INVOKE can Halt *)
  imp_res_tac step_inst_halt_opcodes >>
  gvs[]
  >- suspend "stop"
  >- suspend "return"
  >- (
    (* SINK is pre_codegen_opcode — contradiction with SOME *)
    qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
    simp[generate_inst_plan_def, is_pre_codegen_opcode_def]
  )
  >> suspend "selfdestruct"
QED

Resume gen_inst_halt_sim_reloc[stop]:
  (* Derive: generate_regular_inst_plan produces (ops, ps') *)
  `generate_regular_inst_plan liveness dfg cfg fn inst
     next_liveness is_halting next_is_term bb_label ps = (ops, ps')` by
    (qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[generate_inst_plan_def] >>
     `~is_pre_codegen_opcode STOP` by EVAL_TAC >> simp[]) >>
  `inst.inst_outputs = []` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_opcode` >> fs[]) >>
  `vs' = halt_state (vs with vs_returndata := [])` by
    (imp_res_tac step_inst_stop_halt >> fs[]) >>
  gvs[] >>
  (* Use gen_inst_terminal_setup to get AsmOK intermediate *)
  qspecl_then [`fuel`, `ctx`, `label_offsets`, `offset_to_pc`, `prog`,
    `liveness`, `dfg`, `cfg`, `fn`, `inst`, `next_liveness`,
    `is_halting`, `next_is_term`, `bb_label`, `ps`, `vs`, `as`,
    `ops`, `ps'`, `"STOP"`] mp_tac gen_inst_terminal_setup >>
  (impl_tac >- (
    rpt conj_tac >> gvs[] >> TRY EVAL_TAC >> gvs[]
  )) >>
  strip_tac >>
  (* Terminal STOP step — specialize lo/o2pc *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`, `st'`, `vs`]
    mp_tac terminal_stop_step >>
  (impl_tac >- simp[]) >> strip_tac >>
  (* Compose prefix AsmOK + terminal AsmHalt *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`,
    `LENGTH (execute_plan initial_fmp ops) - 1`, `1`, `as`, `st'`, `st''`]
    mp_tac asm_steps_compose_halt >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexistsl_tac [`LENGTH (execute_plan initial_fmp ops) - 1 + 1`, `st''`] >>
  simp[]
QED

Resume gen_inst_halt_sim_reloc[return]:
  (* Decompose step_inst RETURN *)
  drule_all step_inst_return_halt >> strip_tac >> gvs[] >>
  (* inst.inst_outputs = [] via inst_wf + RETURN opcode *)
  `inst.inst_outputs = ([] : string list)` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_opcode` >> fs[]) >>
  (* gen_inst_terminal_setup_strong -> AsmOK at prefix end *)
  qspecl_then [`fuel`, `ctx`, `label_offsets`, `offset_to_pc`, `prog`,
    `liveness`, `dfg`, `cfg`, `fn`, `inst`, `next_liveness`,
    `is_halting`, `next_is_term`, `bb_label`, `ps`, `vs`, `as`,
    `ops`, `ps'`, `"RETURN"`] mp_tac gen_inst_terminal_setup_strong >>
  (impl_tac >- (
    rpt conj_tac >> gvs[] >> TRY EVAL_TAC >> gvs[]
  )) >>
  strip_tac >>
  (* Get operand values on asm stack *)
  qpat_x_assum `!st_mid. venom_asm_rel _ _ _ st_mid ==> _` mp_tac >>
  qpat_assum `ops = _` (fn th => PURE_REWRITE_TAC[th]) >>
  simp[rich_listTheory.FRONT_APPEND] >>
  disch_then (qspec_then `st'` mp_tac) >>
  (impl_tac >- ASM_REWRITE_TAC[]) >>
  simp[compute_operands_def] >>
  strip_tac >>
  (* Derive stack shape off_val :: sz_val :: rest *)
  SUBGOAL_THEN
    ``?rest_stk. (st':asm_state).as_stack = off_val :: sz_val :: rest_stk``
    STRIP_ASSUME_TAC
  THENL [
    Cases_on `st'.as_stack` >>
    gvs[python_stack_operands_def, ir_specific_operand_order_def] >>
    Cases_on `t` >> gvs[] >>
    qpat_x_assum `!i. i < 2 ==> _`
      (fn th => mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th)) >>
    simp[],
    ALL_TAC] >>
  (* Extract memory_rel from venom_asm_rel *)
  `memory_rel (apply_prefix_ops initial_fmp label_offsets prefix_ops ps).ps_alloc
              vs.vs_memory st'.as_memory` by
    fs[venom_asm_rel_def] >>
  (* Terminal RETURN step *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`, `st'`,
    `off_val`, `sz_val`, `rest_stk`,
    `apply_prefix_ops initial_fmp label_offsets prefix_ops ps`, `vs`]
    mp_tac terminal_return_step >>
  (impl_tac >- (
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (match_mp_tac (GEN_ALL venom_asm_rel_terminal) >>
        qexists_tac `label_offsets` >>
        qexists_tac `apply_prefix_ops initial_fmp label_offsets prefix_ops ps` >>
        first_assum ACCEPT_TAC)
    >- (rpt strip_tac >>
        `(apply_prefix_ops initial_fmp label_offsets prefix_ops ps).ps_alloc.sa_spill_base =
         ps.ps_alloc.sa_spill_base` by simp[apply_prefix_ops_spill_base] >>
        decide_tac)
  )) >> strip_tac >>
  (* Compose prefix AsmOK + terminal AsmHalt *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`,
    `LENGTH (execute_plan initial_fmp ops) - 1`, `1`, `as`, `st'`, `st''`]
    mp_tac asm_steps_compose_halt >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexistsl_tac [`LENGTH (execute_plan initial_fmp ops) - 1 + 1`, `st''`] >>
  simp[]
QED

Resume gen_inst_halt_sim_reloc[selfdestruct]:
  (* Decompose step_inst SELFDESTRUCT *)
  drule_all step_inst_selfdestruct_halt >> strip_tac >> gvs[] >>
  (* inst.inst_outputs = [] via inst_wf + SELFDESTRUCT opcode *)
  `inst.inst_outputs = ([] : string list)` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_opcode` >> fs[]) >>
  (* gen_inst_terminal_setup_strong -> AsmOK at prefix end *)
  qspecl_then [`fuel`, `ctx`, `label_offsets`, `offset_to_pc`, `prog`,
    `liveness`, `dfg`, `cfg`, `fn`, `inst`, `next_liveness`,
    `is_halting`, `next_is_term`, `bb_label`, `ps`, `vs`, `as`,
    `ops`, `ps'`, `"SELFDESTRUCT"`] mp_tac gen_inst_terminal_setup_strong >>
  (impl_tac >- (
    rpt conj_tac >> gvs[] >> TRY EVAL_TAC >> gvs[]
  )) >>
  strip_tac >>
  (* Use operands_on_asm_stack hypothesis to get addr_val at TOS *)
  qpat_x_assum `!st_mid. venom_asm_rel _ _ _ st_mid ==> _` mp_tac >>
  qpat_assum `ops = _` (fn th => PURE_REWRITE_TAC[th]) >>
  simp[rich_listTheory.FRONT_APPEND] >>
  disch_then (qspec_then `st'` mp_tac) >>
  (impl_tac >- ASM_REWRITE_TAC[]) >>
  simp[compute_operands_def, python_stack_operands_def,
       ir_specific_operand_order_def] >>
  strip_tac >>
  SUBGOAL_THEN
    ``?rest_stk. (st':asm_state).as_stack = addr_val :: rest_stk``
    STRIP_ASSUME_TAC
  THENL [
    Cases_on `st'.as_stack` >> gvs[],
    ALL_TAC] >>
  (* Terminal SELFDESTRUCT step *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`, `st'`,
    `addr_val`, `rest_stk`, `vs`]
    mp_tac terminal_selfdestruct_step >>
  (* Extract call_ctx and accounts from venom_asm_rel for st' *)
  `st'.as_call_ctx = vs.vs_call_ctx /\ st'.as_accounts = vs.vs_accounts` by
    (qpat_x_assum `venom_asm_rel _ _ _ st'` mp_tac >>
     PURE_REWRITE_TAC[venom_asm_rel_def] >> strip_tac >> ASM_REWRITE_TAC[]) >>
  (impl_tac >- (
    rpt conj_tac >>
    FIRST [
      first_assum ACCEPT_TAC,
      match_mp_tac (GEN_ALL venom_asm_rel_terminal) >>
        qexists_tac `label_offsets` >>
        qexists_tac `apply_prefix_ops initial_fmp label_offsets prefix_ops ps` >>
        first_assum ACCEPT_TAC
    ]
  )) >> strip_tac >>
  (* Compose prefix AsmOK + terminal AsmHalt *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`,
    `LENGTH (execute_plan initial_fmp ops) - 1`, `1`, `as`, `st'`, `st''`]
    mp_tac asm_steps_compose_halt >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexistsl_tac [`LENGTH (execute_plan initial_fmp ops) - 1 + 1`, `st''`] >>
  qpat_x_assum `addr_val = HD _` (SUBST_ALL_TAC o SYM) >>
  ASM_REWRITE_TAC[]
QED

Finalise gen_inst_halt_sim_reloc;

Theorem gen_inst_halt_sim:
  !fuel ctx label_offsets offset_to_pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps vs as ops ps'.
    label_offsets = SND (compute_label_offsets prog) /\
    offset_to_pc = build_offset_to_pc prog /\
    codegen_ready_fn fn /\
    (* INVOKE runs the callee; its terminal cases are the function
       induction's, which has the callee's simulation as hypothesis. *)
    inst.inst_opcode <> INVOKE /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    ~is_param_opcode inst.inst_opcode /\
    (* EVM compatibility: pipeline obligation *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth: plan_state invariant *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Label resolution: pipeline obligation from compute_label_offsets *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP label_offsets l)) /\
    (* All AsmPushLabel in the executed plan have resolved labels.
       Covers fresh labels from generate_emit_ops (ASSERT/ASSERT_UNREACHABLE/INVOKE).
       Pipeline obligation: compute_label_offsets covers all labels in program. *)
    (!lbl. MEM (AsmPushLabel lbl) (execute_plan initial_fmp ops) ==>
           IS_SOME (FLOOKUP label_offsets lbl)) /\
    (* Provable from generate_inst_plan output (needs new lemma) *)
    prefix_spill_wf initial_fmp label_offsets (FRONT ops) ps /\
    (* After prefix execution, operand values are on the asm stack.
       Plan stacks are bottom-first while assembly stacks are top-first. *)
    (!st_mid. venom_asm_rel label_offsets
        (apply_prefix_ops initial_fmp label_offsets (FRONT ops) ps) vs st_mid ==>
      LENGTH (compute_operands inst) <= LENGTH st_mid.as_stack /\
      !i. i < LENGTH (compute_operands inst) ==>
        eval_operand (EL i (REVERSE (compute_operands inst))) vs =
          SOME (EL i st_mid.as_stack)) /\
    (* RETURN/REVERT: read range below fn_eom (outside spill region).
       Dischargeable: Vyper memory allocator keeps user data below fn_eom. *)
    (!off_v sz_v.
      (inst.inst_opcode = RETURN \/ inst.inst_opcode = REVERT) /\
      eval_operand (EL 0 inst.inst_operands) vs = SOME off_v /\
      eval_operand (EL 1 inst.inst_operands) vs = SOME sz_v ==>
      w2n off_v + w2n sz_v <= ps.ps_alloc.sa_spill_base) /\
    venom_asm_rel label_offsets ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = Halt vs' ==>
      ?n as'.
        asm_steps label_offsets offset_to_pc prog n as = AsmHalt as' /\
        venom_asm_terminal_rel vs' as'
Proof
  rpt strip_tac >> drule_all gen_inst_halt_sim_reloc >> simp[]
QED

(* ===== Per-instruction Abort simulation ===== *)

Theorem venom_asm_rel_fresh_label:
  !prefix p lbl p' lo vs st.
    fresh_label prefix p = (lbl,p') /\ venom_asm_rel lo p vs st ==>
    venom_asm_rel lo p' vs st
Proof
  simp[fresh_label_def, venom_asm_rel_def] >> rpt strip_tac >> gvs[]
QED

Theorem venom_asm_rel_consume_one:
  !lo p vs st v rest pc.
    venom_asm_rel lo p vs st /\ st.as_stack = v :: rest ==>
    venom_asm_rel lo (p with ps_stack := stack_pop 1 p.ps_stack) vs
      (st with <|as_stack := rest; as_pc := pc|>)
Proof
  rpt strip_tac >>
  `plan_stack_rel lo vs p.ps_stack (v::rest)` by
    fs[venom_asm_rel_def] >>
  `1 <= LENGTH p.ps_stack` by fs[plan_stack_rel_def] >>
  drule_all plan_stack_rel_pop >>
  simp[venom_asm_rel_def, stack_pop_def] >>
  fs[venom_asm_rel_def]
QED

Theorem asm_assert_nonzero:
  !lo o2pc prog st v rest.
    asm_block_at prog st.as_pc
      [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"] /\
    st.as_stack = v :: rest /\ v <> 0w /\
    IS_SOME (FLOOKUP lo "revert") ==>
    asm_steps lo o2pc prog 3 st =
      AsmOK (st with <|as_stack := rest; as_pc := st.as_pc + 3|>) /\
    create_safe_prefix lo o2pc prog 3 st
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `FLOOKUP lo "revert"` >> gvs[] >>
  fs[asm_block_at_def] >>
  `EL st.as_pc prog = AsmOp "ISZERO"` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 1) prog = AsmPushLabel "revert"` by
    (first_x_assum (qspec_then `1` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 2) prog = AsmOp "JUMPI"` by
    (first_x_assum (qspec_then `2` mp_tac) >> simp[]) >>
  reverse conj_tac
  >- (rewrite_tac[numLib.num_CONV ``3:num``, create_safe_prefix_suc] >>
      simp[create_safe_def, asm_step_iszero, asm_unop_def, asm_next_def] >>
      rewrite_tac[numLib.num_CONV ``2:num``, create_safe_prefix_suc] >>
      simp[create_safe_def, asm_step_def, asm_next_def] >>
      rewrite_tac[ONE, create_safe_prefix_suc] >> simp[create_safe_def]) >>
  `3 = SUC 2` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac[Once asm_steps_def] >>
  simp[asm_step_iszero, asm_unop_def, asm_next_def] >>
  `2 = SUC 1` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac[Once asm_steps_def] >>
  simp[asm_step_def, asm_next_def] >>
  `1 = SUC 0` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac[asm_steps_def] >>
  simp[asm_step_jumpi, asm_jumpi_def, asm_next_def]
QED

Theorem asm_assert_unreachable_nonzero:
  !lo o2pc prog st v rest lbl off.
    asm_block_at prog st.as_pc
      [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl] /\
    st.as_stack = v :: rest /\ v <> 0w /\
    FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
    FLOOKUP o2pc off = SOME (st.as_pc + 3) ==>
    asm_steps lo o2pc prog 3 st =
      AsmOK (st with <|as_stack := rest; as_pc := st.as_pc + 4|>) /\
    create_safe_prefix lo o2pc prog 3 st
Proof
  rpt gen_tac >> strip_tac >> fs[asm_block_at_def] >>
  `EL st.as_pc prog = AsmPushLabel lbl` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 1) prog = AsmOp "JUMPI"` by
    (first_x_assum (qspec_then `1` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 3) prog = AsmLabel lbl` by
    (first_x_assum (qspec_then `3` mp_tac) >> simp[]) >>
  reverse conj_tac
  >- (rewrite_tac[numLib.num_CONV ``3:num``, create_safe_prefix_suc] >>
      simp[create_safe_def, asm_step_def, asm_next_def] >>
      rewrite_tac[numLib.num_CONV ``2:num``, create_safe_prefix_suc] >>
      simp[create_safe_def, asm_step_jumpi, asm_jumpi_def, asm_next_def] >>
      rewrite_tac[ONE, create_safe_prefix_suc] >> simp[create_safe_def]) >>
  `3 = SUC 2` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac[Once asm_steps_def] >>
  simp[asm_step_def, asm_next_def] >>
  `2 = SUC 1` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac[Once asm_steps_def] >>
  simp[asm_step_jumpi, asm_jumpi_def, asm_next_def] >>
  `1 = SUC 0` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac[asm_steps_def] >> simp[asm_step_def, asm_next_def]
QED

(* 3-step terminal: PushLabel end_lbl; JUMPI (falls through, cond=0w); INVALID *)
Theorem terminal_pushlabel_jumpi_invalid:
  !lo o2pc prog st end_lbl off rest_stk vs.
    asm_block_at prog st.as_pc
      [AsmPushLabel end_lbl; AsmOp "JUMPI"; AsmOp "INVALID";
       AsmLabel end_lbl] /\
    st.as_stack = 0w :: rest_stk /\
    FLOOKUP lo end_lbl = SOME off /\
    venom_asm_terminal_rel vs st ==>
    ?st'.
      asm_steps lo o2pc prog 3 st = AsmFault st' /\
      venom_asm_terminal_rel
        (vs with <| vs_returndata := []; vs_halted := T |>) st' /\
      create_safe_prefix lo o2pc prog 3 st
Proof
  rpt gen_tac >> strip_tac >>
  fs[asm_block_at_def] >>
  `EL st.as_pc prog = AsmPushLabel end_lbl` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 1) prog = AsmOp "JUMPI"` by
    (first_x_assum (qspec_then `1` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 2) prog = AsmOp "INVALID"` by
    (first_x_assum (qspec_then `2` mp_tac) >> simp[]) >>
  `asm_step lo o2pc (AsmPushLabel end_lbl) st =
   AsmOK (asm_next (st with as_stack := n2w off :: st.as_stack))` by
    simp[asm_step_pushlabel_ok] >>
  `create_safe_prefix lo o2pc prog 3 st` by
    (rewrite_tac[numLib.num_CONV ``3:num``, create_safe_prefix_suc] >>
     simp[create_safe_def, asm_next_def] >>
     rewrite_tac[numLib.num_CONV ``2:num``, create_safe_prefix_suc] >>
     simp[create_safe_def, asm_step_jumpi, asm_jumpi_def, asm_next_def] >>
     rewrite_tac[ONE, create_safe_prefix_suc] >> simp[create_safe_def]) >>
  Q.EXISTS_TAC `st with <| as_pc := st.as_pc + 2;
    as_stack := rest_stk; as_returndata := [] |>` >>
  (* PushLabel *)
  `3 = SUC 2` by DECIDE_TAC >> pop_assum SUBST1_TAC >>
  rewrite_tac[Once asm_steps_def] >> simp[asm_next_def] >>
  (* JUMPI fallthrough (cond=0w) *)
  `2 = SUC 1` by DECIDE_TAC >> pop_assum SUBST1_TAC >>
  rewrite_tac[Once asm_steps_def] >>
  simp[asm_step_jumpi, asm_jumpi_def, asm_next_def] >>
  (* INVALID *)
  `1 = SUC 0` by DECIDE_TAC >> pop_assum SUBST1_TAC >>
  rewrite_tac[asm_steps_def] >>
  simp[asm_step_invalid] >>
  fs[venom_asm_terminal_rel_def]
QED

(* apply_prefix_ops initial_fmp depends only on ps_stack and ps_spilled.
   Two states agreeing on those fields produce the same result. *)

Theorem emit_one_input_ss_align_from_spill_wf:
  !opc next_liveness op ps ops ps' lo.
    emit_one_input opc next_liveness op ps = (ops, ps') /\
    (!op1 off1 op2 off2.
       FLOOKUP ps.ps_spilled op1 = SOME off1 /\
       FLOOKUP ps.ps_spilled op2 = SOME off2 /\
       op1 <> op2 ==> off1 + 32 <= off2 \/ off2 + 32 <= off1) /\
    prefix_spill_wf initial_fmp lo ops ps /\
    ~(?l. op = Label l /\ opc = INVOKE) /\
    (* Non-spilled Var operands on the stack have depth <= 15 *)
    (!s d. op = Var s /\ MEM s next_liveness /\
           ~IS_SOME (FLOOKUP ps.ps_spilled (Var s)) /\
           stack_get_depth (Var s) ps.ps_stack = SOME d ==> d <= 15) ==>
    (apply_prefix_ops initial_fmp lo ops ps).ps_stack = ps'.ps_stack /\
    (apply_prefix_ops initial_fmp lo ops ps).ps_spilled = ps'.ps_spilled
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `emit_one_input _ _ _ _ = _` mp_tac >>
  simp[emit_one_input_def, LET_THM] >>
  Cases_on `is_var_operand op /\ IS_SOME (FLOOKUP ps.ps_spilled op)`
  >- (
    (* Restore case *)
    simp[] >>
    Cases_on `do_restore op ps` >>
    rename1 `do_restore op ps = (restore_ops, ps1)` >> simp[] >>
    `(apply_prefix_ops initial_fmp lo restore_ops ps).ps_stack = ps1.ps_stack /\
     (apply_prefix_ops initial_fmp lo restore_ops ps).ps_spilled = ps1.ps_spilled` by
      (irule do_restore_ss_align >> metis_tac[]) >>
    Cases_on `op` >> fs[is_var_operand_def]
    >- (
      (* Var v after restore: op is at TOS, so dist = 0 *)
      (* Derive stack_get_depth from do_restore before case splitting *)
      `stack_get_depth (Var s) ps1.ps_stack = SOME 0` by (
        qpat_x_assum `do_restore _ _ = _` mp_tac >>
        simp[do_restore_def, LET_THM] >>
        Cases_on `FLOOKUP ps.ps_spilled (Var s)` >> simp[] >>
        strip_tac >> gvs[] >> simp[stack_get_depth_push]) >>
      Cases_on `MEM s next_liveness` >> simp[]
      >- (
        Cases_on `do_dup 0 ps1` >>
        rename1 `do_dup 0 ps1 = (dup_ops, ps2)` >>
        simp[] >> strip_tac >> gvs[] >>
        gvs[do_dup_def, stack_dup_def, stack_peek_def] >>
        simp[apply_prefix_ops_append] >>
        qmatch_goalsub_abbrev_tac `apply_prefix_ops initial_fmp lo _ ps_mid` >>
        simp[apply_prefix_ops_def, apply_prefix_op_def,
             apply_simple_op_def] >>
        `ps_mid.ps_stack = ps1.ps_stack` by simp[Abbr `ps_mid`] >>
        gvs[]
      )
      >> (strip_tac >> gvs[])
    )
  )
  >> (
    (* No-restore case *)
    simp[] >>
    Cases_on `op` >> fs[is_var_operand_def]
    >- ( (* Lit *)
      strip_tac >> gvs[apply_prefix_ops_def,
        apply_prefix_op_def, apply_simple_op_def, stack_push_def]
    )
    >- ( (* Var, not spilled *)
      Cases_on `MEM s next_liveness` >> simp[]
      >- (
        Cases_on `stack_get_depth (Var s) ps.ps_stack` >> simp[]
        >- simp[apply_prefix_ops_def]
        >- (
          rename1 `stack_get_depth _ _ = SOME dist` >>
          Cases_on `do_dup dist ps` >>
          rename1 `do_dup dist ps = (dup_ops, ps2)` >>
          simp[] >> strip_tac >> gvs[] >>
          (* From precondition: dist <= 15 *)
          `dist <= 15` by (first_x_assum irule >> simp[]) >>
          metis_tac[do_dup_align]
        )
      )
      >- simp[apply_prefix_ops_def]
    )
    >- ( (* Label *)
      Cases_on `opc = INVOKE`
      >- gvs[]
      >> (simp[] >> strip_tac >> gvs[apply_prefix_ops_def,
          apply_prefix_op_def, apply_simple_op_def, stack_push_def])
    )
  )
QED

Theorem asm_revert_postamble[local]:
  !lo o2pc prog st vs.
    asm_block_at prog st.as_pc (execute_plan initial_fmp revert_postamble) /\
    venom_asm_terminal_rel vs st ==>
    ?out. asm_steps lo o2pc prog 4 st = AsmRevert out /\
      venom_asm_terminal_rel (halt_state (set_returndata [] vs)) out /\
      create_safe_prefix lo o2pc prog 4 st
Proof
  rpt strip_tac >>
  fs[revert_postamble_def, execute_plan_def, exec_stack_op_def,
     asm_block_at_def] >>
  `EL st.as_pc prog = AsmLabel "revert"` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 1) prog = AsmPush (encode_num_bytes_fuel 32 0)` by
    (first_x_assum (qspec_then `1` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 2) prog = AsmOp "DUP1"` by
    (first_x_assum (qspec_then `2` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 3) prog = AsmOp "REVERT"` by
    (first_x_assum (qspec_then `3` mp_tac) >> simp[]) >>
  `!s. 0 < LENGTH s.as_stack ==>
     asm_step lo o2pc (AsmOp "DUP1") s =
       AsmOK (asm_next (s with as_stack := HD s.as_stack :: s.as_stack))` by
    (qspecl_then [`lo`, `o2pc`, `0`] mp_tac asm_step_dup_ok >>
     simp[dup_name_def, HD]) >>
  `word_of_bytes F (0w:bytes32) (REVERSE (encode_num_bytes_fuel 32 0)) = 0w`
    by EVAL_TAC >>
  qexists `st with <|as_pc := st.as_pc + 3; as_returndata := []|>` >>
  conj_tac
  >- (`4 = SUC 3` by decide_tac >> pop_assum SUBST1_TAC >>
      rewrite_tac[Once asm_steps_def] >> simp[asm_step_def, asm_next_def] >>
      `3 = SUC 2` by decide_tac >> pop_assum SUBST1_TAC >>
      rewrite_tac[Once asm_steps_def] >> simp[asm_step_def, asm_next_def] >>
      `2 = SUC 1` by decide_tac >> pop_assum SUBST1_TAC >>
      rewrite_tac[Once asm_steps_def] >> simp[asm_dup_def, asm_next_def] >>
      `1 = SUC 0` by decide_tac >> pop_assum SUBST1_TAC >>
      rewrite_tac[asm_steps_def] >> simp[stackOpAsmSimTheory.asm_step_revert, asm_revert_op_def,
           asm_state_component_equality]) >>
  conj_tac
  >- fs[venom_asm_terminal_rel_def, halt_state_def, set_returndata_def] >>
  rewrite_tac[numLib.num_CONV ``4:num``, create_safe_prefix_suc] >>
  simp[create_safe_def, asm_step_def, asm_next_def] >>
  rewrite_tac[numLib.num_CONV ``3:num``, create_safe_prefix_suc] >>
  simp[create_safe_def, asm_step_def, asm_next_def] >>
  rewrite_tac[numLib.num_CONV ``2:num``, create_safe_prefix_suc] >>
  simp[create_safe_def, asm_dup_def, asm_next_def] >>
  rewrite_tac[ONE, create_safe_prefix_suc] >>
  simp[create_safe_def]
QED

Theorem asm_assert_zero_jump[local]:
  !lo o2pc prog st rest off pc.
    asm_block_at prog st.as_pc
      [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"] /\
    st.as_stack = 0w :: rest /\
    FLOOKUP lo "revert" = SOME off /\ off < dimword (:256) /\
    FLOOKUP o2pc off = SOME pc ==>
    asm_steps lo o2pc prog 3 st =
      AsmOK (st with <|as_stack := rest; as_pc := pc|>) /\
    create_safe_prefix lo o2pc prog 3 st
Proof
  rpt gen_tac >> strip_tac >> fs[asm_block_at_def] >>
  `EL st.as_pc prog = AsmOp "ISZERO"` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 1) prog = AsmPushLabel "revert"` by
    (first_x_assum (qspec_then `1` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 2) prog = AsmOp "JUMPI"` by
    (first_x_assum (qspec_then `2` mp_tac) >> simp[]) >>
  conj_tac
  >- (`3 = SUC 2` by decide_tac >> pop_assum SUBST1_TAC >>
      rewrite_tac[Once asm_steps_def] >>
      simp[asm_step_iszero, asm_unop_def, asm_next_def] >>
      `2 = SUC 1` by decide_tac >> pop_assum SUBST1_TAC >>
      rewrite_tac[Once asm_steps_def] >> simp[asm_step_def, asm_next_def] >>
      `1 = SUC 0` by decide_tac >> pop_assum SUBST1_TAC >>
      rewrite_tac[asm_steps_def] >> simp[asm_step_jumpi, asm_jumpi_def]) >>
  rewrite_tac[numLib.num_CONV ``3:num``, create_safe_prefix_suc] >>
  simp[create_safe_def, asm_step_iszero, asm_unop_def, asm_next_def] >>
  rewrite_tac[numLib.num_CONV ``2:num``, create_safe_prefix_suc] >>
  simp[create_safe_def, asm_step_def, asm_next_def] >>
  rewrite_tac[ONE, create_safe_prefix_suc] >> simp[create_safe_def]
QED

Theorem asm_assert_zero_revert:
  !lo o2pc prog st rest off pc vs.
    asm_block_at prog st.as_pc
      [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"] /\
    st.as_stack = 0w :: rest /\
    FLOOKUP lo "revert" = SOME off /\ off < dimword (:256) /\
    FLOOKUP o2pc off = SOME pc /\
    asm_block_at prog pc (execute_plan initial_fmp revert_postamble) /\
    venom_asm_terminal_rel vs st ==>
    ?out. asm_steps lo o2pc prog 7 st = AsmRevert out /\
      venom_asm_terminal_rel (halt_state (set_returndata [] vs)) out /\
      create_safe_prefix lo o2pc prog 7 st
Proof
  rpt strip_tac >>
  drule_all asm_assert_zero_jump >> strip_tac >>
  `venom_asm_terminal_rel vs
     (st with <|as_stack := rest; as_pc := pc|>)` by
    fs[venom_asm_terminal_rel_def] >>
  `asm_block_at prog
     (st with <|as_stack := rest; as_pc := pc|>).as_pc
     (execute_plan initial_fmp revert_postamble)` by simp[] >>
  drule_all asm_revert_postamble >>
  disch_then (qspecl_then [`lo`, `o2pc`] strip_assume_tac) >>
  rename1 `asm_steps lo o2pc prog 4 _ = AsmRevert out` >>
  qexists `out` >> simp[] >>
  `7 = (3:num) + 4` by simp[] >> pop_assum SUBST1_TAC >>
  conj_tac
  >- (irule asm_steps_compose_revert >> goal_assum drule >> simp[]) >>
  irule create_safe_prefix_compose >> goal_assum drule >> simp[]
QED

(* Kept under this theory's name for the compiler-proof integration branch. *)
Theorem stack_find_el = stackModelTheory.stack_find_el

Theorem stack_get_phi_depth_var_not_marker:
  !ops stk d.
    stack_get_phi_depth (FILTER is_var_operand ops) stk = SOME d ==>
    d < LENGTH stk /\ stack_peek d stk <> dead_stack_marker
Proof
  rw[stack_get_phi_depth_def] >>
  drule stack_find_bound >> strip_tac >>
  drule stack_find_el >> strip_tac >>
  `stack_peek d stk = EL d (REVERSE stk)` by (
    qspecl_then [`d`, `stk`] mp_tac EL_REVERSE >>
    simp[stack_peek_def] >>
    `PRE (LENGTH stk - d) = LENGTH stk - (d + 1)` by decide_tac >>
    fs[LENGTH_REVERSE] >> decide_tac) >>
  fs[MEM_FILTER] >>
  Cases_on `EL d (REVERSE stk)` >>
  gvs[is_var_operand_def, dead_stack_marker_def]
QED

(* spill_seq_first_off_unique and do_dup_deep_not_spill_wf deleted:
   replaced by depth <= 15 precondition approach. *)

Theorem bump_prefix_spill_wf_append[local]:
  !l1 l2 lo ps.
    prefix_spill_wf initial_fmp lo (l1 ++ l2) ps <=>
    prefix_spill_wf initial_fmp lo l1 ps /\
    prefix_spill_wf initial_fmp lo l2
      (apply_prefix_ops initial_fmp lo l1 ps)
Proof
  ACCEPT_TAC doSwapSimTheory.prefix_spill_wf_append
QED

Theorem bump_emit_one_input_ss_align_shallow[local]:
  !opc nl op ps ops ps' lo.
    emit_one_input opc nl op ps = (ops,ps') /\
    spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
    prefix_spill_wf initial_fmp lo ops ps /\
    (!v d. op = Var v /\ MEM v nl /\
      ~IS_SOME (FLOOKUP ps.ps_spilled op) /\
      stack_get_depth op ps.ps_stack = SOME d ==> d <= 15) /\
    ~(?l. op = Label l /\ opc = INVOKE) ==>
    (apply_prefix_ops initial_fmp lo ops ps).ps_stack = ps'.ps_stack /\
    (apply_prefix_ops initial_fmp lo ops ps).ps_spilled = ps'.ps_spilled /\
    (apply_prefix_ops initial_fmp lo ops ps).ps_alloc.sa_next_offset =
      ps'.ps_alloc.sa_next_offset
Proof
  rpt gen_tac >> strip_tac >>
  `!op1 off1 op2 off2.
     FLOOKUP ps.ps_spilled op1 = SOME off1 /\
     FLOOKUP ps.ps_spilled op2 = SOME off2 /\ op1 <> op2 ==>
     off1 + 32 <= off2 \/ off2 + 32 <= off1` by
    fs[spill_alloc_layout_wf_def] >>
  qpat_x_assum `emit_one_input _ _ _ _ = _` mp_tac >>
  simp[emit_one_input_def, LET_THM] >>
  Cases_on `is_var_operand op /\ IS_SOME (FLOOKUP ps.ps_spilled op)`
  >- (simp[] >>
      Cases_on `do_restore op ps` >>
      rename1 `do_restore op ps = (restore_ops, ps1)` >> simp[] >>
      `(apply_prefix_ops initial_fmp lo restore_ops ps).ps_stack = ps1.ps_stack /\
       (apply_prefix_ops initial_fmp lo restore_ops ps).ps_spilled = ps1.ps_spilled /\
       (apply_prefix_ops initial_fmp lo restore_ops ps).ps_alloc.sa_spill_base =
         ps1.ps_alloc.sa_spill_base /\
       (apply_prefix_ops initial_fmp lo restore_ops ps).ps_alloc.sa_next_offset =
         ps1.ps_alloc.sa_next_offset` by
        (qspecl_then [`op`, `ps`, `restore_ops`, `ps1`, `lo`] mp_tac
           do_restore_relevant_align_layout >> simp[LET_THM]) >>
      Cases_on `op` >> fs[is_var_operand_def]
      >- (`stack_get_depth (Var s) ps1.ps_stack = SOME 0` by
            (qpat_x_assum `do_restore _ _ = _` mp_tac >>
             simp[do_restore_def, LET_THM] >>
             Cases_on `FLOOKUP ps.ps_spilled (Var s)` >> simp[] >>
             strip_tac >> gvs[] >> simp[stack_get_depth_push]) >>
          Cases_on `MEM s nl` >> simp[]
          >- (Cases_on `do_dup 0 ps1` >>
              rename1 `do_dup 0 ps1 = (dup_ops, ps2)` >>
              simp[] >> strip_tac >> gvs[] >>
              gvs[do_dup_def, stack_dup_def, stack_peek_def] >>
              simp[apply_prefix_ops_append] >>
              qmatch_goalsub_abbrev_tac `apply_prefix_ops initial_fmp lo _ ps_mid` >>
              simp[apply_prefix_ops_def, apply_prefix_op_def, apply_simple_op_def] >>
              `ps_mid.ps_stack = ps1.ps_stack` by simp[Abbr `ps_mid`] >> gvs[])
          >> (strip_tac >> gvs[])))
  >> (simp[] >> Cases_on `op` >> fs[is_var_operand_def]
      >- (strip_tac >> gvs[apply_prefix_ops_def,
            apply_prefix_op_def, apply_simple_op_def, stack_push_def])
      >- (Cases_on `MEM s nl` >> simp[]
          >- (Cases_on `stack_get_depth (Var s) ps.ps_stack` >> simp[]
              >- gvs[apply_prefix_ops_def]
              >- (gvs[] >> rename1 `stack_get_depth _ _ = SOME dist` >>
                  Cases_on `do_dup dist ps` >>
                  rename1 `do_dup dist ps = (dup_ops, ps2)` >>
                  simp[] >> strip_tac >> gvs[] >>
                  Cases_on `dist <= 15`
                  >- metis_tac[do_dup_align]
                   >> fs[]))
          >- simp[apply_prefix_ops_def])
      >- (Cases_on `opc = INVOKE`
          >- gvs[]
          >> (simp[] >> strip_tac >> gvs[apply_prefix_ops_def,
                apply_prefix_op_def, apply_simple_op_def, stack_push_def])))
QED

(* Equivalent shallow premise in the operand-generic form used by the
   bounded deep-DUP caller proofs. *)
Theorem bump_emit_one_input_ss_align_deep_safe[local]:
  !opc nl op ps ops ps' lo.
    emit_one_input opc nl op ps = (ops,ps') /\
    spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
    prefix_spill_wf initial_fmp lo ops ps /\
    (!d. is_var_operand op /\ MEM (operand_to_string op) nl /\
         FLOOKUP ps.ps_spilled op = NONE /\
         stack_get_depth op ps.ps_stack = SOME d ==> d <= 15) /\
    ~(?l. op = Label l /\ opc = INVOKE) ==>
    (apply_prefix_ops initial_fmp lo ops ps).ps_stack = ps'.ps_stack /\
    (apply_prefix_ops initial_fmp lo ops ps).ps_spilled = ps'.ps_spilled /\
    (apply_prefix_ops initial_fmp lo ops ps).ps_alloc.sa_next_offset =
      ps'.ps_alloc.sa_next_offset
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`opc`, `nl`, `op`, `ps`, `ops`, `ps'`, `lo`]
    mp_tac bump_emit_one_input_ss_align_shallow >>
  (impl_tac >- (simp[] >> rpt strip_tac >>
    gvs[is_var_operand_def, operand_to_string_def])) >> simp[]
QED

Theorem assert_input_full_rel[local]:
  !opc nl op ps input_ops p1 lo o2pc prog vs st suffix.
    emit_one_input opc nl op ps = (input_ops,p1) /\
    spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
    (!d. is_var_operand op /\ MEM (operand_to_string op) nl /\
         FLOOKUP ps.ps_spilled op = NONE /\
         stack_get_depth op ps.ps_stack = SOME d ==> d <= 15) /\
    opc <> INVOKE /\
    prefix_wf lo (LENGTH ps.ps_stack) input_ops /\
    EVERY is_prefix_op input_ops /\
    suffix <> [] /\
    prefix_spill_wf initial_fmp lo (FRONT (input_ops ++ suffix)) ps /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc
      (execute_plan initial_fmp (input_ops ++ suffix)) ==>
    ?st1.
      asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp input_ops))
        st = AsmOK st1 /\
      venom_asm_rel lo p1 vs st1 /\
      asm_block_at prog st1.as_pc (execute_plan initial_fmp suffix) /\
      st1.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp input_ops)
Proof
  rpt gen_tac >> strip_tac >>
  `prefix_spill_wf initial_fmp lo input_ops ps` by
    (qpat_x_assum `prefix_spill_wf _ _ (FRONT _) _` mp_tac >>
     simp[FRONT_APPEND_NOT_NIL] >> metis_tac[prefix_spill_wf_prefix]) >>
  `(apply_prefix_ops initial_fmp lo input_ops ps).ps_stack = p1.ps_stack /\
   (apply_prefix_ops initial_fmp lo input_ops ps).ps_spilled = p1.ps_spilled /\
   (apply_prefix_ops initial_fmp lo input_ops ps).ps_alloc.sa_next_offset =
     p1.ps_alloc.sa_next_offset` by
    (irule bump_emit_one_input_ss_align_deep_safe >> simp[] >> metis_tac[]) >>
  `p1.ps_alloc.sa_spill_base =
   (apply_prefix_ops initial_fmp lo input_ops ps).ps_alloc.sa_spill_base` by
    metis_tac[emit_one_input_spill_base, apply_prefix_ops_spill_base] >>
  drule_all prefix_sim >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  qexists_tac `st_mid` >> simp[] >>
  irule venom_asm_rel_sem_stack_transport >>
  qexists_tac `apply_prefix_ops initial_fmp lo input_ops ps` >>
  simp[plan_stack_sem_eq_refl]
QED

(* After emit_one_input (non-INVOKE), the operand is accessible on the
   output plan stack, provided the accessibility precondition holds. *)
Theorem emit_one_input_on_stack[local]:
  !opc next_liveness op ps ops ps'.
    emit_one_input opc next_liveness op ps = (ops, ps') /\
    opc <> INVOKE /\
    (is_var_operand op ==>
       (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
       IS_SOME (FLOOKUP ps.ps_spilled op)) ==>
    ?d. stack_get_depth op ps'.ps_stack = SOME d /\ d <= 15
Proof
  rpt strip_tac >>
  qpat_x_assum `emit_one_input _ _ _ _ = _` mp_tac >>
  simp[emit_one_input_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >>
  Cases_on `op`
  >- ((* Lit *) simp[] >> strip_tac >> gvs[stack_get_depth_push])
  >- (suspend "var_case")
  >> (* Label *) simp[] >> strip_tac >> gvs[stack_get_depth_push]
QED

Resume emit_one_input_on_stack[var_case]:
  simp[is_var_operand_def] >>
  Cases_on `FLOOKUP ps.ps_spilled (Var s)` >>
  simp[do_restore_def] >>
  Cases_on `MEM s next_liveness` >> simp[]
  >- suspend "unspilled_live"
  >- suspend "unspilled_dead"
  >- suspend "spilled_live"
  >> suspend "spilled_dead"
QED

Resume emit_one_input_on_stack[unspilled_live]:
  `?d. stack_get_depth (Var s) ps.ps_stack = SOME d /\ d <= 15` by
    (gvs[is_var_operand_def]) >>
  simp[] >> strip_tac >> gvs[] >>
  `ps' = SND (do_dup d ps)` by (Cases_on `do_dup d ps` >> gvs[]) >>
  gvs[] >> Q.EXISTS_TAC `0` >> simp[] >>
  drule stack_get_depth_props >> strip_tac >>
  simp[stack_dup_def, GSYM stack_push_def, stack_get_depth_push]
QED

Resume emit_one_input_on_stack[unspilled_dead]:
  strip_tac >> gvs[is_var_operand_def]
QED

Resume emit_one_input_on_stack[spilled_live]:
  simp[stack_get_depth_push] >> strip_tac >> gvs[] >>
  Q.EXISTS_TAC `0` >> simp[] >>
  simp[stack_dup_def, stack_peek_def, stack_push_def, EL_LENGTH_SNOC,
       stack_get_depth_def, REVERSE_SNOC, stack_find_def]
QED

Resume emit_one_input_on_stack[spilled_dead]:
  strip_tac >> gvs[stack_get_depth_push]
QED

Finalise emit_one_input_on_stack[local];

Theorem assert_reorder_spill_wf[local]:
  !dfg op ps rops p2 lo d.
    reorder_plan dfg [op] ps = (rops,p2) /\
    (~is_var_operand op \/ FLOOKUP ps.ps_spilled op = NONE) /\
    stack_get_depth op ps.ps_stack = SOME d /\ d <= 15 ==>
    prefix_spill_wf initial_fmp lo rops ps
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `d <= 16` by decide_tac >>
  `reorder_one dfg [op] 0 op ps = (rops,p2)` by
    metis_tac[reorder_plan_single_shallow] >>
  pop_assum mp_tac >>
  simp[reorder_one_def, LET_THM, stack_get_unfixed_depth_empty_window,
       do_swap_def, prefix_spill_wf_def, spill_op_wf_def] >>
  rpt IF_CASES_TAC >> strip_tac >>
  gvs[prefix_spill_wf_def, spill_op_wf_def]
QED

Theorem assert_reorder_full_rel[local]:
  !dfg op ps rops p2 lo vs st o2pc prog suffix d.
    reorder_plan dfg [op] ps = (rops,p2) /\
    (~is_var_operand op \/ FLOOKUP ps.ps_spilled op = NONE) /\
    stack_get_depth op ps.ps_stack = SOME d /\ d <= 15 /\
    op <> dead_stack_marker /\
    (!at. operand_equiv dfg op at ==> at <> dead_stack_marker) /\
    (!at. (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled) /\
      operand_equiv dfg op at ==>
      operand_val vs lo op = operand_val vs lo at) /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp (rops ++ suffix)) ==>
    ?st2.
      asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp rops)) st =
        AsmOK st2 /\
      venom_asm_rel lo p2 vs st2 /\
      asm_block_at prog st2.as_pc (execute_plan initial_fmp suffix) /\
      st2.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp rops) /\
      st2.as_stack <> [] /\
      operand_val vs lo op = SOME (HD st2.as_stack)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `1 <= LENGTH ps.ps_stack` by
    (drule stack_get_depth_bound >> simp[]) >>
  `prefix_wf lo (LENGTH ps.ps_stack) rops` by
    (qspecl_then [`dfg`, `[op]`, `ps`, `lo`] mp_tac
      (delet reorder_plan_wf_len) >> simp[]) >>
  `EVERY is_prefix_op rops` by metis_tac[prefix_wf_every_prefix_op] >>
  `prefix_spill_wf initial_fmp lo rops ps` by
    (irule assert_reorder_spill_wf >> metis_tac[]) >>
  qpat_x_assum `asm_block_at _ _ _` mp_tac >>
  rewrite_tac[execute_plan_append, asm_block_at_append] >> strip_tac >>
  drule_all mixed_prefix_venom_asm_rel >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  `reorder_one dfg [op] 0 op ps = (rops,p2)` by
    (`d <= 16` by decide_tac >> metis_tac[reorder_plan_single_shallow]) >>
  `plan_stack_sem_eq lo vs
      (apply_prefix_ops initial_fmp lo rops ps).ps_stack p2.ps_stack /\
   (apply_prefix_ops initial_fmp lo rops ps).ps_spilled = p2.ps_spilled /\
   (apply_prefix_ops initial_fmp lo rops ps).ps_alloc.sa_spill_base =
      p2.ps_alloc.sa_spill_base /\
   (apply_prefix_ops initial_fmp lo rops ps).ps_alloc.sa_next_offset =
      p2.ps_alloc.sa_next_offset` by
    (qspecl_then [`dfg`, `[op]`, `0`, `op`, `ps`, `rops`, `p2`, `lo`, `vs`, `d`]
       mp_tac reorder_one_shallow_sem_align >>
     simp[LET_THM, stack_get_unfixed_depth_empty_window] >> metis_tac[]) >>
  `venom_asm_rel lo p2 vs st'` by
    (irule venom_asm_rel_sem_stack_transport >>
     qexists_tac `apply_prefix_ops initial_fmp lo rops ps` >> simp[]) >>
  `1 <= LENGTH p2.ps_stack` by
    (qspecl_then [`dfg`, `[op]`, `0`, `op`, `ps`, `lo`]
       mp_tac (delet reorder_one_wf_len) >> simp[]) >>
  `st'.as_stack <> []` by
    (fs[venom_asm_rel_def] >> imp_res_tac plan_stack_rel_length >>
     Cases_on `st'.as_stack` >> gvs[]) >>
  qexists_tac `st'` >> simp[] >>
  conj_tac >- metis_tac[ADD_COMM] >>
  irule reorder_single_op_val_on_tos >> simp[] >>
  goal_assum $ drule_at Any >>
  fs[venom_asm_rel_def] >> metis_tac[]
QED

Theorem assert_prepare_full_rel[local]:
  !opc op nl ps inp p1 dfg reo p2 lo vs st o2pc prog suffix v.
    emit_input_plan opc [op] nl ps = (inp,p1) /\
    reorder_plan dfg [op] p1 = (reo,p2) /\
    opc <> INVOKE /\
    spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
    (is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. op = Label l ==> IS_SOME (FLOOKUP lo l)) /\
    op <> dead_stack_marker /\
    (!at. operand_equiv dfg op at ==> at <> dead_stack_marker) /\
    (!at. (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ at = op) /\
      operand_equiv dfg op at ==>
      operand_val vs lo op = operand_val vs lo at) /\
    operand_val vs lo op = SOME v /\
    suffix <> [] /\
    prefix_spill_wf initial_fmp lo (FRONT (inp ++ reo ++ suffix)) ps /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc
      (execute_plan initial_fmp (inp ++ reo ++ suffix)) ==>
    ?st2 rest.
      asm_steps lo o2pc prog
        (LENGTH (execute_plan initial_fmp (inp ++ reo))) st = AsmOK st2 /\
      venom_asm_rel lo p2 vs st2 /\
      st2.as_stack = v :: rest /\
      asm_block_at prog st2.as_pc (execute_plan initial_fmp suffix) /\
      st2.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp (inp ++ reo))
Proof
  rpt gen_tac >> strip_tac >>
  `emit_one_input opc nl op ps = (inp,p1)` by
    metis_tac[emit_input_plan_one] >>
  `?d. stack_get_depth op p1.ps_stack = SOME d /\ d <= 15` by
    (irule emit_one_input_on_stack >> metis_tac[]) >>
  `prefix_wf lo (LENGTH ps.ps_stack) inp` by
    (qspecl_then [`[op]`, `opc`, `nl`, `ps`, `lo`]
      mp_tac emit_input_plan_wf_len >> simp[]) >>
  `EVERY is_prefix_op inp` by metis_tac[prefix_wf_every_prefix_op] >>
  `!d. is_var_operand op /\ MEM (operand_to_string op) nl /\
       FLOOKUP ps.ps_spilled op = NONE /\
       stack_get_depth op ps.ps_stack = SOME d ==> d <= 15` by
    (rpt strip_tac >> fs[] >> metis_tac[optionTheory.SOME_11]) >>
  `reo ++ suffix <> []` by simp[] >>
  `asm_block_at prog st.as_pc
     (execute_plan initial_fmp (inp ++ (reo ++ suffix))) /\
   prefix_spill_wf initial_fmp lo (FRONT (inp ++ (reo ++ suffix))) ps` by
    metis_tac[APPEND_ASSOC] >>
  qpat_x_assum `suffix <> []` kall_tac >>
  drule_all assert_input_full_rel >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  `!at. (MEM at p1.ps_stack \/ at IN FDOM p1.ps_spilled) /\
    operand_equiv dfg op at ==>
    operand_val vs lo op = operand_val vs lo at` by
    (drule_at (Pat `emit_input_plan _ _ _ _ = _`)
       emit_input_plan_inventory_subset >> simp[] >> metis_tac[]) >>
  drule emit_single_input_not_spilled >> disch_tac >>
  drule_all assert_reorder_full_rel >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  qexistsl_tac [`st2`, `TL st2.as_stack`] >>
  rewrite_tac[execute_plan_append, LENGTH_APPEND] >>
  conj_tac
  >- (irule asm_steps_compose_ok >> goal_assum $ drule_at Any >> simp[]) >>
  `st2.as_pc = st.as_pc +
     (LENGTH (execute_plan initial_fmp inp) +
      LENGTH (execute_plan initial_fmp reo))` by decide_tac >>
  simp[] >> Cases_on `st2.as_stack` >> gvs[]
QED

Theorem assert_prefix_shape[local]:
  !op nl ps inp p1 dfg reo p2 lo.
    emit_input_plan ASSERT [op] nl ps = (inp,p1) /\
    reorder_plan dfg [op] p1 = (reo,p2) /\
    1 <= LENGTH p1.ps_stack /\
    (!l. op = Label l ==> IS_SOME (FLOOKUP lo l)) ==>
    prefix_wf lo (LENGTH ps.ps_stack) (inp ++ reo) /\
    EVERY is_prefix_op (inp ++ reo) /\
    prefix_end_len lo (LENGTH ps.ps_stack) (inp ++ reo) =
      LENGTH p2.ps_stack /\ 1 <= LENGTH p2.ps_stack
Proof
  rpt strip_tac >>
  qspecl_then [`[op]`, `ASSERT`, `nl`, `ps`, `lo`]
    mp_tac emit_input_plan_wf_len >> simp[] >> strip_tac >>
  qspecl_then [`dfg`, `[op]`, `p1`, `lo`]
    mp_tac (delet reorder_plan_wf_len) >> simp[] >> strip_tac >>
  `prefix_wf lo (LENGTH ps.ps_stack) (inp ++ reo)` by
    (irule prefix_wf_append >> simp[]) >>
  `1 <= LENGTH p2.ps_stack` by
    (qspecl_then [`dfg`, `[op]`, `p1`, `reo`, `p2`]
       mp_tac reorder_plan_target_length >> simp[]) >>
  simp[prefix_end_len_append] >>
  metis_tac[prefix_wf_every_prefix_op]
QED

Theorem assert_prefix_operand[local]:
  !op nl ps inp p1 dfg reo p2 lo vs mid.
    emit_one_input ASSERT nl op ps = (inp,p1) /\
    reorder_plan dfg [op] p1 = (reo,p2) /\
    (!op1 off1 op2 off2.
       FLOOKUP ps.ps_spilled op1 = SOME off1 /\
       FLOOKUP ps.ps_spilled op2 = SOME off2 /\ op1 <> op2 ==>
       off1 + 32 <= off2 \/ off2 + 32 <= off1) /\
    prefix_spill_wf initial_fmp lo inp ps /\
    (is_var_operand op ==>
       (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
       IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!s d. op = Var s /\ MEM s nl /\
       ~IS_SOME (FLOOKUP ps.ps_spilled (Var s)) /\
       stack_get_depth (Var s) ps.ps_stack = SOME d ==> d <= 15) /\
    op <> dead_stack_marker /\
    (!at. operand_equiv dfg op at ==> at <> dead_stack_marker) /\
    (!at. (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ at = op) /\
       operand_equiv dfg op at ==>
       operand_val vs lo op = operand_val vs lo at) /\
    venom_asm_rel lo (apply_prefix_ops initial_fmp lo (inp ++ reo) ps) vs mid /\
    mid.as_stack <> [] ==>
    operand_val vs lo op = SOME (HD mid.as_stack)
Proof
  rpt gen_tac >> strip_tac >>
  `(apply_prefix_ops initial_fmp lo inp ps).ps_stack = p1.ps_stack /\
   (apply_prefix_ops initial_fmp lo inp ps).ps_spilled = p1.ps_spilled` by
    (irule emit_one_input_ss_align_from_spill_wf >>
     goal_assum drule >> simp[] >>
     qexistsl [`nl`, `op`, `ASSERT`] >> simp[]) >>
  `(apply_prefix_ops initial_fmp lo (inp ++ reo) ps).ps_stack =
   (apply_prefix_ops initial_fmp lo reo p1).ps_stack` by
    (rewrite_tac[apply_prefix_ops_append] >>
     irule (cj 1 apply_prefix_ops_ext_stack_spilled) >> simp[]) >>
  `!at. (MEM at p1.ps_stack \/ at IN FDOM p1.ps_spilled) /\
    operand_equiv dfg op at ==>
    operand_val vs lo op = operand_val vs lo at` by
    (drule_at (Pat `emit_one_input _ _ _ _ = _`)
       emit_one_input_inventory_subset >> metis_tac[]) >>
  drule emit_one_input_on_stack >> simp[] >> strip_tac >>
  `~is_var_operand op \/ FLOOKUP p1.ps_spilled op = NONE` by
    (qspecl_then [`ASSERT`, `nl`, `op`, `ps`] mp_tac emit_one_input_var_not_spilled >>
     simp[finite_mapTheory.flookup_thm] >> metis_tac[]) >>
  irule reorder_single_op_val_on_tos >> simp[] >>
  qexistsl [`dfg`, `initial_fmp`, `p1`] >>
  goal_assum (drule_at (Pat `reorder_plan _ _ _ = _`)) >> simp[] >>
  conj_tac >- (metis_tac[]) >>
  fs[venom_asm_rel_def]
QED

Theorem assert_abort_sim:
  !fuel ctx label_offsets offset_to_pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps vs as ops ps' a.
    inst.inst_opcode = ASSERT /\
    codegen_ready_fn fn /\
    (* INVOKE runs the callee; its terminal cases are the function
       induction's, which has the callee's simulation as hypothesis. *)
    inst.inst_opcode <> INVOKE /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    ~is_param_opcode inst.inst_opcode /\
    (* EVM compatibility: pipeline obligation *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth: plan_state invariant *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Label resolution: pipeline obligation from compute_label_offsets *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP label_offsets l)) /\
    (* All AsmPushLabel in the executed plan have resolved labels.
       Pipeline obligation: compute_label_offsets covers all labels in program. *)
    (!lbl. MEM (AsmPushLabel lbl) (execute_plan initial_fmp ops) ==>
           IS_SOME (FLOOKUP label_offsets lbl)) /\
    (* ASSERT's failure branch jumps to the shared revert postamble that
       codegen appends after the functions' code (context_plan_ops). *)
    (inst.inst_opcode = ASSERT ==>
     ?off pc. FLOOKUP label_offsets "revert" = SOME off /\
              off < dimword (:256) /\
              FLOOKUP offset_to_pc off = SOME pc /\
              asm_block_at prog pc (execute_plan initial_fmp revert_postamble)) /\
    (* Provable from generate_inst_plan output (needs new lemma) *)
    prefix_spill_wf initial_fmp label_offsets (FRONT ops) ps /\
    (* Spill offsets are non-overlapping.
       Dischargeable from spill_alloc_wf invariant maintained by plan_state. *)
    (!op1 off1 op2 off2.
       FLOOKUP ps.ps_spilled op1 = SOME off1 /\
       FLOOKUP ps.ps_spilled op2 = SOME off2 /\
       op1 <> op2 ==> off1 + 32 <= off2 \/ off2 + 32 <= off1) /\
    (* Label operands have consistent values between eval_operand
       and operand_val (the plan-stack-based evaluation).
       Dischargeable: trivially true when vs.vs_labels = FEMPTY (normal case). *)
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs label_offsets op) /\
    (* DFG operand_equiv is sound: equivalent operands have the same
       runtime value. Dischargeable from DFG construction correctness. *)
    (!op1 op2. MEM op1 (compute_operands inst) /\
               (MEM op2 ps.ps_stack \/ op2 IN FDOM ps.ps_spilled \/
                MEM op2 (compute_operands inst)) /\
               operand_equiv dfg op1 op2 ==>
               operand_val vs label_offsets op1 =
               operand_val vs label_offsets op2) /\
    (* Live source operands cannot be dead markers or their DFG aliases. *)
    (!op. MEM op (compute_operands inst) ==>
       op <> dead_stack_marker /\
       !at. operand_equiv dfg op at ==> at <> dead_stack_marker) /\
    (* RETURN/REVERT: read range below fn_eom (outside spill region).
       Dischargeable: Vyper memory allocator keeps user data below fn_eom. *)
    (!off_v sz_v.
      (inst.inst_opcode = RETURN \/ inst.inst_opcode = REVERT) /\
      eval_operand (EL 0 inst.inst_operands) vs = SOME off_v /\
      eval_operand (EL 1 inst.inst_operands) vs = SOME sz_v ==>
      w2n off_v + w2n sz_v <= ps.ps_alloc.sa_spill_base) /\
    (* Non-spilled Var operands on the stack have depth <= 15.
       Dischargeable: invariant maintained by reduce_depth in input plan. *)
    (!op d. MEM op (compute_operands inst) /\
            is_var_operand op /\
            ~IS_SOME (FLOOKUP ps.ps_spilled op) /\
            stack_get_depth op ps.ps_stack = SOME d ==> d <= 15) /\
    (* Operands are accessible: on stack or spilled.
       Dischargeable from def_dominates_uses + plan_state invariant
       (all defined vars tracked in stack or spills). *)
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
          (?d. stack_get_depth op ps.ps_stack = SOME d) \/
          IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    venom_asm_rel label_offsets ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = Abort a vs' ==>
      ?n as'.
        ((a = Revert_abort /\
          asm_steps label_offsets offset_to_pc prog n as = AsmRevert as') \/
         (a = ExHalt_abort /\
          asm_steps label_offsets offset_to_pc prog n as = AsmFault as')) /\
        venom_asm_terminal_rel vs' as'
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  drule_at (Pat `step_inst _ _ _ _ = _`) step_inst_assert_abort >>
  simp[] >> strip_tac >> gvs[] >>
  drule_all assert_plan_decompose >> strip_tac >> gvs[] >>
  rename1 `emit_input_plan ASSERT [cond] next_liveness ps = (inp,p1)` >>
  `emit_one_input ASSERT next_liveness cond ps = (inp,p1)` by
    (qpat_x_assum `emit_input_plan _ _ _ _ = _` mp_tac >>
     simp[emit_input_plan_def, LET_THM] >>
     CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >>
     `operand_vars [] = []` by EVAL_TAC >>
     simp[] >> metis_tac[pairTheory.PAIR]) >>
  `prefix_wf label_offsets (LENGTH ps.ps_stack) (inp ++ reo) /\
   EVERY is_prefix_op (inp ++ reo) /\
   prefix_end_len label_offsets (LENGTH ps.ps_stack) (inp ++ reo) =
     LENGTH p2.ps_stack /\ 1 <= LENGTH p2.ps_stack` by
    (irule assert_prefix_shape >>
     goal_assum (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
     simp[] >> metis_tac[]) >>
  `?mid. asm_steps label_offsets offset_to_pc prog
      (LENGTH (execute_plan initial_fmp (inp ++ reo))) as = AsmOK mid /\
    venom_asm_rel label_offsets
      (apply_prefix_ops initial_fmp label_offsets (inp ++ reo) ps) vs mid /\
    asm_block_at prog mid.as_pc
      [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"] /\
    LENGTH mid.as_stack = LENGTH p2.ps_stack` by
    (mp_tac prefix_sim >>
     disch_then (qspecl_then [`label_offsets`, `offset_to_pc`, `prog`,
       `ps`, `vs`, `as`, `inp ++ reo`,
       `[SOEmit "ISZERO"; SOPushLabel "revert"; SOEmit "JUMPI"]`] mp_tac) >>
     impl_tac >- (simp[]) >>
     simp[execute_plan_def, exec_stack_op_def] >> metis_tac[]) >>
  `mid.as_stack <> []` by (Cases_on `mid.as_stack` >> gvs[]) >>
  `prefix_spill_wf initial_fmp label_offsets inp ps` by
    (qpat_x_assum `prefix_spill_wf _ _ (FRONT _) _` mp_tac >>
     simp[FRONT_APPEND_NOT_NIL] >> metis_tac[prefix_spill_wf_prefix]) >>
  `operand_val vs label_offsets cond = SOME (HD mid.as_stack)` by
    (irule assert_prefix_operand >> simp[] >>
     goal_assum (drule_at (Pat `emit_one_input _ _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `venom_asm_rel _ _ _ _`)) >>
     goal_assum (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
     simp[] >> conj_tac
     >- (rpt strip_tac >> gvs[is_var_operand_def] >> metis_tac[]) >>
     Cases_on `is_var_operand cond` >> simp[] >>
     Cases_on `FLOOKUP ps.ps_spilled cond` >> gvs[] >> metis_tac[]) >>
  `mid.as_stack = 0w :: TL mid.as_stack` by
    (Cases_on `mid.as_stack` >> gvs[]) >>
  `venom_asm_terminal_rel vs mid` by
    (irule venom_asm_rel_terminal >> goal_assum (drule_at Any)) >>
  drule_all asm_assert_zero_revert >> strip_tac >>
  goal_assum (drule_at Any) >> simp[] >>
  qexists `LENGTH (execute_plan initial_fmp (inp ++ reo)) + 7` >>
  irule asm_steps_compose_revert >> goal_assum (drule_at Any) >>
  goal_assum (drule_at Any)
QED

(* When step_inst returns Abort, the generated plan produces AsmRevert/AsmFault *)
Theorem create_plan_actual_prefix_split[local]:
  !liveness dfg cfg fn inst nl halting next_term bb ps ops ps' lo.
    generate_inst_plan liveness dfg cfg fn inst nl halting next_term bb ps =
      SOME (ops,ps') /\
    inst_wf inst /\
    MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) nl ps)).ps_stack /\
    (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) ==>
    ?pre name tail.
      pre = FST (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps) ++
        FST (reorder_plan dfg (compute_operands inst)
          (SND (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps))) /\
      venom_to_evm_name inst.inst_opcode = SOME name /\
      ops = pre ++ SOEmit name :: tail /\
      prefix_wf lo (LENGTH ps.ps_stack) pre /\ EVERY is_prefix_op pre
Proof
  rpt gen_tac >> strip_tac >>
  `?name. venom_to_evm_name inst.inst_opcode = SOME name` by
    gvs[MEM, venom_to_evm_name_def] >>
  `inst.inst_opcode <> JMP /\ ~is_commutative inst.inst_opcode /\
   (!n psx. generate_emit_ops inst n psx =
      ([SOEmit name],psx)) /\
   generate_regular_inst_plan liveness dfg cfg fn inst nl halting next_term bb ps =
     (ops,ps')` by
    (qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     gvs[MEM, generate_inst_plan_def, generate_emit_ops_def, venom_to_evm_name_def,
         is_param_opcode_def, is_pre_codegen_opcode_def,
         is_unlowered_fmp_opcode_def, is_raw_fmp_opcode_def,
         is_unlowered_internal_call_opcode_def, is_commutative_def]) >>
  qpat_x_assum `generate_regular_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_regular_inst_plan_def, LET_THM] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  `prefix_wf lo (LENGTH ps.ps_stack) (input_ops ++ reorder_ops)` by
    (qspecl_then [`compute_operands inst`, `inst.inst_opcode`, `nl`, `ps`, `lo`]
       mp_tac emit_input_plan_wf_len >>
     (impl_tac >- gvs[]) >> (impl_tac >- gvs[]) >> strip_tac >>
     qspecl_then [`dfg`, `compute_operands inst`, `ps1`, `lo`]
       mp_tac (REWRITE_RULE [LET_THM] reorder_plan_wf_len) >>
     (impl_tac >- gvs[]) >>
     disch_then (strip_assume_tac o REWRITE_RULE [pairTheory.PAIR]) >> gvs[] >>
     irule prefix_wf_append >> gvs[]) >>
  `EVERY is_prefix_op (input_ops ++ reorder_ops)` by
    metis_tac[prefix_wf_every_prefix_op] >>
  Cases_on `inst.inst_outputs = []` >> gvs[] >>
  metis_tac[APPEND_NIL]
QED

Theorem create_plan_actual_prefix_setup[local]:
  !liveness dfg cfg fn inst nl halting next_term bb ps ops ps' lo o2pc prog vs st.
    generate_inst_plan liveness dfg cfg fn inst nl halting next_term bb ps =
      SOME (ops,ps') /\
    inst_wf inst /\
    MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) nl ps)).ps_stack /\
    (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp ops) ==>
    ?pre name tail mid.
      pre = FST (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps) ++
        FST (reorder_plan dfg (compute_operands inst)
          (SND (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps))) /\
      venom_to_evm_name inst.inst_opcode = SOME name /\
      ops = pre ++ SOEmit name :: tail /\
      asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp pre)) st = AsmOK mid /\
      venom_asm_rel lo (apply_prefix_ops initial_fmp lo pre ps) vs mid /\
      asm_block_at prog mid.as_pc (execute_plan initial_fmp (SOEmit name :: tail)) /\
      mid.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp pre)
Proof
  rpt gen_tac >> strip_tac >>
  `?pre name tail.
    pre = FST (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps) ++
      FST (reorder_plan dfg (compute_operands inst)
        (SND (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps))) /\
    venom_to_evm_name inst.inst_opcode = SOME name /\
    ops = pre ++ SOEmit name :: tail /\
    prefix_wf lo (LENGTH ps.ps_stack) pre /\ EVERY is_prefix_op pre` by
    metis_tac[create_plan_actual_prefix_split] >>
  qexistsl_tac [`pre`, `name`, `tail`] >>
  `?mid.
    asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp pre)) st = AsmOK mid /\
    venom_asm_rel lo (apply_prefix_ops initial_fmp lo pre ps) vs mid /\
    asm_block_at prog mid.as_pc (execute_plan initial_fmp (SOEmit name :: tail)) /\
    mid.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp pre)` by
    (qpat_x_assum `pre = _` kall_tac >>
     qpat_x_assum `venom_to_evm_name _ = SOME name` kall_tac >>
     qpat_x_assum `ops = _` SUBST_ALL_TAC >>
     qspecl_then [`lo`, `o2pc`, `prog`, `ps`, `vs`, `st`, `pre`,
       `SOEmit name :: tail`] mp_tac prefix_sim >>
     (impl_tac >- simp[]) >> metis_tac[]) >>
  qexists_tac `mid` >> simp[]
QED

Theorem create_plan_prefix_alignment[local]:
  !dfg inputs opc nl ps lo vs mid.
    opc <> INVOKE /\ LENGTH inputs <= 16 /\
    LENGTH inputs <= LENGTH (SND (emit_input_plan opc inputs nl ps)).ps_stack /\
    (!x a y b. FLOOKUP ps.ps_spilled x = SOME a /\
      FLOOKUP ps.ps_spilled y = SOME b /\ x <> y ==>
      a + 32 <= b \/ b + 32 <= a) /\
    (!op. MEM op inputs /\ is_var_operand op ==>
      MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled) /\
    (!op. MEM op inputs ==> eval_operand op vs = operand_val vs lo op) /\
    (!op. MEM op inputs ==> op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker) /\
    (!op at. MEM op inputs /\
      (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at inputs) /\
      operand_equiv dfg op at ==>
        operand_val vs lo op = operand_val vs lo at) /\
    prefix_spill_wf initial_fmp lo
      (FST (emit_input_plan opc inputs nl ps) ++
       FST (reorder_plan dfg inputs (SND (emit_input_plan opc inputs nl ps)))) ps /\
    venom_asm_rel lo (apply_prefix_ops initial_fmp lo
      (FST (emit_input_plan opc inputs nl ps) ++
       FST (reorder_plan dfg inputs (SND (emit_input_plan opc inputs nl ps)))) ps) vs mid ==>
    LENGTH inputs <= LENGTH mid.as_stack /\
    (!i. i < LENGTH inputs ==>
      eval_operand (EL i (REVERSE inputs)) vs = SOME (EL i mid.as_stack))
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `emit_input_plan opc inputs nl ps` >>
  Cases_on `reorder_plan dfg inputs (SND (emit_input_plan opc inputs nl ps))` >>
  gvs[] >>
  rename1 `emit_input_plan opc inputs nl ps = (iops, ips)` >>
  rename1 `reorder_plan dfg inputs ips = (rops, rps)` >>
  `prefix_spill_wf initial_fmp lo iops ps /\
   prefix_spill_wf initial_fmp lo rops (apply_prefix_ops initial_fmp lo iops ps)` by
    metis_tac[prefix_spill_wf_append_reorder] >>
  `!op at. MEM op inputs /\
    (MEM at ips.ps_stack \/ at IN FDOM ips.ps_spilled) /\
    operand_equiv dfg op at ==>
    operand_val vs lo op = operand_val vs lo at` by
    (drule_at (Pat `emit_input_plan _ _ _ _ = _`)
       emit_input_plan_alias_transport >>
     disch_then (qspecl_then [`inputs`, `dfg`, `vs`, `lo`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `plan_stack_sem_eq lo vs
    (apply_prefix_ops initial_fmp lo iops ps).ps_stack ips.ps_stack` by
    (`iops = FST (emit_input_plan opc inputs nl ps)` by simp[] >>
     `ips = SND (emit_input_plan opc inputs nl ps)` by
       (qpat_assum `emit_input_plan _ _ _ _ = _`
         (fn th => pure_rewrite_tac[th, pairTheory.SND]) >> REFL_TAC) >>
     pop_assum SUBST1_TAC >> pop_assum SUBST1_TAC >>
     irule emit_input_plan_same_initial_stack_value_replay >> simp[] >> metis_tac[]) >>
  `!x a y b.
    FLOOKUP (apply_prefix_ops initial_fmp lo iops ps).ps_spilled x = SOME a /\
    FLOOKUP (apply_prefix_ops initial_fmp lo iops ps).ps_spilled y = SOME b /\
    x <> y ==> a + 32 <= b \/ b + 32 <= a` by
    (match_mp_tac safe_prefix_spilled_separated >> metis_tac[]) >>
  `!x. LIST_ELEM_COUNT x inputs <= LIST_ELEM_COUNT x ips.ps_stack` by
    metis_tac[emit_input_plan_stack_counts] >>
  `plan_stack_sem_eq lo vs
    (apply_prefix_ops initial_fmp lo rops
      (apply_prefix_ops initial_fmp lo iops ps)).ps_stack rps.ps_stack` by
    (drule emit_input_plan_vars_not_spilled >> disch_tac >>
     qspecl_then [`dfg`, `inputs`, `ips`, `rops`, `rps`,
       `apply_prefix_ops initial_fmp lo iops ps`, `lo`, `vs`]
       mp_tac reorder_plan_materialised_stack_value_replay >>
     simp[] >> metis_tac[]) >>
  `plan_stack_rel lo vs rps.ps_stack mid.as_stack` by
    (irule plan_stack_rel_sem_eq >>
     qexists_tac `(apply_prefix_ops initial_fmp lo rops
       (apply_prefix_ops initial_fmp lo iops ps)).ps_stack` >>
     gvs[venom_asm_rel_def, apply_prefix_ops_append]) >>
  `LENGTH inputs <= LENGTH rps.ps_stack` by
    metis_tac[reorder_plan_materialised_length_floor] >>
  `!j. j < LENGTH inputs ==>
    stack_peek (LENGTH inputs - 1 - j) rps.ps_stack = EL j inputs` by
    metis_tac[reorder_plan_materialised_order] >>
  qpat_x_assum `plan_stack_rel _ _ _ _` mp_tac >>
  simp[plan_stack_rel_def] >> strip_tac >>
  rpt strip_tac >>
  `LENGTH inputs - 1 - i < LENGTH inputs` by decide_tac >>
  qpat_x_assum `!j. j < LENGTH inputs ==> _`
    (qspec_then `LENGTH inputs - 1 - i` mp_tac) >>
  simp[stack_peek_def] >>
  `LENGTH inputs - 1 - (LENGTH inputs - 1 - i) = i` by decide_tac >>
  simp[] >> strip_tac >>
  qpat_x_assum `!i. i < LENGTH rps.ps_stack ==> _`
    (qspec_then `i` mp_tac) >>
  simp[EL_REVERSE] >>
  `PRE (LENGTH mid.as_stack - i) = LENGTH mid.as_stack - (i + 1)` by decide_tac >>
  `PRE (LENGTH inputs - i) = LENGTH inputs - (i + 1)` by decide_tac >>
  `MEM (EL (LENGTH inputs - (i + 1)) inputs) inputs` by
    (irule EL_MEM >> decide_tac) >>
  asm_rewrite_tac[] >>
  qpat_x_assum `!op. MEM op inputs ==> op <> _ /\ _` drule >>
  qpat_x_assum `!op. MEM op inputs ==> eval_operand _ _ = _` drule >>
  metis_tac[]
QED

Theorem create_plan_aligned_prefix_setup[local]:
  !liveness dfg cfg fn inst nl halting next_term bb ps ops ps' lo o2pc prog vs st.
    generate_inst_plan liveness dfg cfg fn inst nl halting next_term bb ps =
      SOME (ops,ps') /\
    inst_wf inst /\
    MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) nl ps)).ps_stack /\
    (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    (!x a y b. FLOOKUP ps.ps_spilled x = SOME a /\
      FLOOKUP ps.ps_spilled y = SOME b /\ x <> y ==>
      a + 32 <= b \/ b + 32 <= a) /\
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d) \/ IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!op. MEM op (compute_operands inst) ==>
      eval_operand op vs = operand_val vs lo op) /\
    (!op1 op2. MEM op1 (compute_operands inst) /\
      (MEM op2 ps.ps_stack \/ op2 IN FDOM ps.ps_spilled \/
       MEM op2 (compute_operands inst)) /\ operand_equiv dfg op1 op2 ==>
      operand_val vs lo op1 = operand_val vs lo op2) /\
    (!op. MEM op (compute_operands inst) ==>
      op <> dead_stack_marker /\ ~operand_equiv dfg op dead_stack_marker) /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp ops) ==>
    ?pre name tail mid.
      venom_to_evm_name inst.inst_opcode = SOME name /\
      ops = pre ++ SOEmit name :: tail /\
      asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp pre)) st = AsmOK mid /\
      venom_asm_rel lo (apply_prefix_ops initial_fmp lo pre ps) vs mid /\
      asm_block_at prog mid.as_pc (execute_plan initial_fmp (SOEmit name :: tail)) /\
      LENGTH (compute_operands inst) <= LENGTH mid.as_stack /\
      (!i. i < LENGTH (compute_operands inst) ==>
        eval_operand (EL i (REVERSE (compute_operands inst))) vs = SOME (EL i mid.as_stack))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all create_plan_actual_prefix_setup >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  qexistsl_tac [`pre`, `name`, `tail`, `mid`] >>
  `prefix_spill_wf initial_fmp lo pre ps` by
    (irule prefix_spill_wf_front_prefix >>
     qexists_tac `SOEmit name :: tail` >> metis_tac[NOT_CONS_NIL]) >>
  `LENGTH (compute_operands inst) <= LENGTH mid.as_stack /\
    (!i. i < LENGTH (compute_operands inst) ==>
      eval_operand (EL i (REVERSE (compute_operands inst))) vs = SOME (EL i mid.as_stack))` by
    (qpat_x_assum `pre = _` SUBST_ALL_TAC >>
     irule create_plan_prefix_alignment >> simp[] >>
     goal_assum (drule_at Any) >>
     conj_tac >- metis_tac[] >>
     simp[] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >-
       (rpt strip_tac >>
        qpat_x_assum `!op. MEM op _ /\ is_var_operand op ==> _` drule_all >>
        strip_tac
        >- (drule stack_get_depth_props >>
            simp[stack_peek_def] >> strip_tac >>
            `LENGTH ps.ps_stack - (d + 1) < LENGTH ps.ps_stack` by decide_tac >>
            disj1_tac >> metis_tac[EL_MEM]) >>
        disj2_tac >>
        qpat_x_assum `IS_SOME _` mp_tac >>
        simp[finite_mapTheory.FLOOKUP_DEF] >>
        Cases_on `op IN FDOM ps.ps_spilled` >> simp[]) >>
     gvs[] >> simp[]) >>
  simp[]
QED

Theorem eval_operands_indexed[local]:
  !xs vs vals. eval_operands xs vs = SOME vals ==>
    LENGTH vals = LENGTH xs /\
    (!i. i < LENGTH xs ==>
      eval_operand (EL i xs) vs = SOME (EL i vals))
Proof
  Induct >> simp[eval_operands_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  first_x_assum drule >> strip_tac >> simp[] >>
  Cases >> simp[]
QED

Theorem evaluated_aligned_stack[local]:
  eval_operands operands vs = SOME vals /\
  LENGTH operands <= LENGTH stk /\
  (!i. i < LENGTH operands ==>
    eval_operand (EL i operands) vs = SOME (EL i stk)) ==>
  stk = vals ++ DROP (LENGTH operands) stk
Proof
  strip_tac >> drule eval_operands_indexed >> strip_tac >>
  `TAKE (LENGTH operands) stk = vals` by
    (irule LIST_EQ >> simp[LENGTH_TAKE] >>
     rpt strip_tac >> simp[EL_TAKE] >> metis_tac[optionTheory.SOME_11]) >>
  metis_tac[TAKE_DROP]
QED

Theorem step_inst_create_abort:
  !fuel ctx inst vs a vs'.
    inst.inst_opcode = CREATE /\ ~vs.vs_call_ctx.cc_static /\
    step_inst fuel ctx inst vs = Abort a vs' ==>
    ?val_op off_op sz_op value offset sz out.
      inst.inst_operands = [val_op; off_op; sz_op] /\
      inst.inst_outputs = [out] /\
      eval_operand val_op vs = SOME value /\
      eval_operand off_op vs = SOME offset /\
      eval_operand sz_op vs = SOME sz /\
      (w2n sz > 2 * max_code_size \/ vs.vs_outcomes = []) /\
      a = ExHalt_abort /\ vs' = halt_state (set_returndata [] vs)
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = Abort _ _` mp_tac >>
  simp[Once step_inst_def, is_terminator_def] >>
  simp[Once step_inst_base_def] >>
  simp[exec_create_abort_iff, AllCaseEqs()] >> metis_tac[]
QED

Theorem step_inst_create2_abort:
  !fuel ctx inst vs a vs'.
    inst.inst_opcode = CREATE2 /\ ~vs.vs_call_ctx.cc_static /\
    step_inst fuel ctx inst vs = Abort a vs' ==>
    ?val_op off_op sz_op salt_op value offset sz salt out.
      inst.inst_operands = [val_op; off_op; sz_op; salt_op] /\
      inst.inst_outputs = [out] /\
      eval_operand val_op vs = SOME value /\
      eval_operand off_op vs = SOME offset /\
      eval_operand sz_op vs = SOME sz /\
      eval_operand salt_op vs = SOME salt /\
      (w2n sz > 2 * max_code_size \/ vs.vs_outcomes = []) /\
      a = ExHalt_abort /\ vs' = halt_state (set_returndata [] vs)
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = Abort _ _` mp_tac >>
  simp[Once step_inst_def, is_terminator_def] >>
  simp[Once step_inst_base_def] >>
  simp[exec_create_abort_iff, AllCaseEqs()] >> metis_tac[]
QED

Theorem step_inst_exhausted_call_abort:
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  inst_wf inst /\ vs.vs_outcomes = [] /\
  step_inst fuel ctx inst vs = Abort a vs' ==>
  a = ExHalt_abort /\ vs' = halt_state (set_returndata [] vs) /\
  ?vals. eval_operands inst.inst_operands vs = SOME vals
Proof
  simp[MEM] >> strip_tac >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  qpat_x_assum `step_inst _ _ _ _ = Abort _ _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs,
       exec_ext_call_def, exec_delegatecall_def, exec_create_def,
       eval_operands_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[eval_operands_def, optionTheory.IS_SOME_EXISTS, AllCaseEqs()]
QED

Theorem terminal_exhausted_call_fault_step:
  asm_block_at prog st.as_pc [AsmOp name] /\
  st.as_stack = vals ++ rest /\ st.as_outcomes = [] /\
  MEM (name, LENGTH vals)
    [("CALL",7); ("STATICCALL",6); ("DELEGATECALL",6);
     ("CREATE",3); ("CREATE2",4)] /\
  venom_asm_terminal_rel vs st ==>
  ?st'. asm_steps lo o2pc prog 1 st = AsmFault st' /\
    venom_asm_terminal_rel (halt_state (set_returndata [] vs)) st'
Proof
  strip_tac >> fs[asm_block_at_def] >>
  `?out. asm_step lo o2pc (AsmOp name) st = AsmFault out /\
    venom_asm_terminal_rel (halt_state (set_returndata [] vs)) out` by
    (gvs[LENGTH_EQ_NUM_compute] >>
     simp[asm_step_def, asm_step_op_def, asm_step_arith_def,
          asm_step_compare_def, asm_step_bitwise_def, asm_step_memory_def,
          asm_step_control_def, asm_step_extcall_def] >>
     simp[asm_exec_call_def, asm_exec_staticcall_def, asm_exec_delegatecall_def,
          asm_exec_create_def, asm_exec_create2_def] >>
     simp[asm_consume_call_outcome_def, asm_consume_create_outcome_def] >>
     rpt IF_CASES_TAC >>
     gvs[venom_asm_terminal_rel_def, halt_state_def, set_returndata_def]) >>
  qexists_tac `out` >>
  `1 = SUC 0` by simp[] >> pop_assum SUBST1_TAC >>
  simp[Once asm_steps_def] >> gvs[]
QED

Theorem terminal_create_fault_step:
  !lo o2pc prog st value offset sz rest vs.
    asm_block_at prog st.as_pc [AsmOp "CREATE"] /\
    st.as_stack = value :: offset :: sz :: rest /\
    venom_asm_terminal_rel vs st /\
    w2n sz > 2 * max_code_size ==>
    ?st'. asm_steps lo o2pc prog 1 st = AsmFault st' /\
      venom_asm_terminal_rel (halt_state (set_returndata [] vs)) st'
Proof
  rpt strip_tac >>
  fs[asm_block_at_def] >>
  `asm_step lo o2pc (AsmOp "CREATE") st =
   AsmFault (st with as_returndata := [])` by
    simp[asm_step_def, asm_step_op_def,
         asm_step_arith_def, asm_step_compare_def,
         asm_step_bitwise_def, asm_step_memory_def,
         asm_step_control_def, asm_step_extcall_def,
         asm_exec_create_def] >>
  `1 = SUC 0` by simp[] >>
  pop_assum SUBST1_TAC >>
  simp[Once asm_steps_def, asm_steps_def] >>
  fs[venom_asm_terminal_rel_def, halt_state_def, set_returndata_def]
QED

Theorem terminal_create2_fault_step:
  !lo o2pc prog st value offset sz salt rest vs.
    asm_block_at prog st.as_pc [AsmOp "CREATE2"] /\
    st.as_stack = value :: offset :: sz :: salt :: rest /\
    venom_asm_terminal_rel vs st /\
    w2n sz > 2 * max_code_size ==>
    ?st'. asm_steps lo o2pc prog 1 st = AsmFault st' /\
      venom_asm_terminal_rel (halt_state (set_returndata [] vs)) st'
Proof
  rpt strip_tac >>
  fs[asm_block_at_def] >>
  `asm_step lo o2pc (AsmOp "CREATE2") st =
   AsmFault (st with as_returndata := [])` by
    simp[asm_step_def, asm_step_op_def,
         asm_step_arith_def, asm_step_compare_def,
         asm_step_bitwise_def, asm_step_memory_def,
         asm_step_control_def, asm_step_extcall_def,
         asm_exec_create2_def] >>
  `1 = SUC 0` by simp[] >>
  pop_assum SUBST1_TAC >>
  simp[Once asm_steps_def, asm_steps_def] >>
  fs[venom_asm_terminal_rel_def, halt_state_def, set_returndata_def]
QED

Theorem gen_inst_abort_sim_reloc:
  !fuel ctx label_offsets offset_to_pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps vs as ops ps' a.
    offset_to_pc = build_offset_to_pc prog /\
    codegen_ready_fn fn /\
    (* INVOKE runs the callee; its terminal cases are the function
       induction's, which has the callee's simulation as hypothesis. *)
    inst.inst_opcode <> INVOKE /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    ~is_param_opcode inst.inst_opcode /\
    (* EVM compatibility: pipeline obligation *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth: plan_state invariant *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Label resolution: pipeline obligation from compute_label_offsets *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP label_offsets l)) /\
    (* All AsmPushLabel in the executed plan have resolved labels.
       Pipeline obligation: compute_label_offsets covers all labels in program. *)
    (!lbl. MEM (AsmPushLabel lbl) (execute_plan initial_fmp ops) ==>
           IS_SOME (FLOOKUP label_offsets lbl)) /\
    (* ASSERT's failure branch jumps to the shared revert postamble that
       codegen appends after the functions' code (context_plan_ops). *)
    (inst.inst_opcode = ASSERT ==>
     ?off pc. FLOOKUP label_offsets "revert" = SOME off /\
              off < dimword (:256) /\
              FLOOKUP offset_to_pc off = SOME pc /\
              asm_block_at prog pc (execute_plan initial_fmp revert_postamble)) /\
    (* Provable from generate_inst_plan output (needs new lemma) *)
    prefix_spill_wf initial_fmp label_offsets (FRONT ops) ps /\
    (* Spill offsets are non-overlapping.
       Dischargeable from spill_alloc_wf invariant maintained by plan_state. *)
    (!op1 off1 op2 off2.
       FLOOKUP ps.ps_spilled op1 = SOME off1 /\
       FLOOKUP ps.ps_spilled op2 = SOME off2 /\
       op1 <> op2 ==> off1 + 32 <= off2 \/ off2 + 32 <= off1) /\
    (* After prefix execution, operand values are on the asm stack.
       Plan stacks are bottom-first while assembly stacks are top-first.
       Not for ASSERT and ASSERT_UNREACHABLE: their FRONT ops ends with the
       label push of the failure branch, and their proofs locate the
       condition themselves. *)
    (~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE] ==>
     !st_mid. venom_asm_rel label_offsets
        (apply_prefix_ops initial_fmp label_offsets (FRONT ops) ps) vs st_mid ==>
      LENGTH (compute_operands inst) <= LENGTH st_mid.as_stack /\
      !i. i < LENGTH (compute_operands inst) ==>
        eval_operand (EL i (REVERSE (compute_operands inst))) vs =
          SOME (EL i st_mid.as_stack)) /\
    (* Label operands have consistent values between eval_operand
       and operand_val (the plan-stack-based evaluation).
       Dischargeable: trivially true when vs.vs_labels = FEMPTY (normal case). *)
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs label_offsets op) /\
    (* DFG operand_equiv is sound: equivalent operands have the same
       runtime value. Dischargeable from DFG construction correctness. *)
    (!op1 op2. MEM op1 (compute_operands inst) /\
               (MEM op2 ps.ps_stack \/ op2 IN FDOM ps.ps_spilled \/
                MEM op2 (compute_operands inst)) /\
               operand_equiv dfg op1 op2 ==>
               operand_val vs label_offsets op1 =
               operand_val vs label_offsets op2) /\
    (* Live source operands cannot be dead markers or their DFG aliases. *)
    (!op. MEM op (compute_operands inst) ==>
       op <> dead_stack_marker /\
       !at. operand_equiv dfg op at ==> at <> dead_stack_marker) /\
    (* RETURN/REVERT: read range below fn_eom (outside spill region).
       Dischargeable: Vyper memory allocator keeps user data below fn_eom. *)
    (!off_v sz_v.
      (inst.inst_opcode = RETURN \/ inst.inst_opcode = REVERT) /\
      eval_operand (EL 0 inst.inst_operands) vs = SOME off_v /\
      eval_operand (EL 1 inst.inst_operands) vs = SOME sz_v ==>
      w2n off_v + w2n sz_v <= ps.ps_alloc.sa_spill_base) /\
    (* Non-spilled Var operands on the stack have depth <= 15.
       Dischargeable: invariant maintained by reduce_depth in input plan. *)
    (!op d. MEM op (compute_operands inst) /\
            is_var_operand op /\
            ~IS_SOME (FLOOKUP ps.ps_spilled op) /\
            stack_get_depth op ps.ps_stack = SOME d ==> d <= 15) /\
    (* Operands are accessible: on stack or spilled.
       Dischargeable from def_dominates_uses + plan_state invariant
       (all defined vars tracked in stack or spills). *)
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
          (?d. stack_get_depth op ps.ps_stack = SOME d) \/
          IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (* Venom aborts at a static frame's state writes; the assembly
       semantics doesn't model static frames yet (S7). *)
    ~vs.vs_call_ctx.cc_static /\
    venom_asm_rel label_offsets ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = Abort a vs' ==>
      ?n as'.
        ((a = Revert_abort /\
          asm_steps label_offsets offset_to_pc prog n as = AsmRevert as') \/
         (a = ExHalt_abort /\
          asm_steps label_offsets offset_to_pc prog n as = AsmFault as')) /\
        venom_asm_terminal_rel vs' as'
Proof
  rpt strip_tac >>
  (* ASSERT is assert_abort_sim above. *)
  Cases_on `inst.inst_opcode = ASSERT`
  >- (qspecl_then [`fuel`, `ctx`, `label_offsets`, `offset_to_pc`, `prog`,
        `liveness`, `dfg`, `cfg`, `fn`, `inst`, `next_liveness`, `is_halting`,
        `next_is_term`, `bb_label`, `ps`, `vs`, `as`, `ops`, `ps'`, `a`]
        mp_tac assert_abort_sim >>
      impl_tac >- ASM_REWRITE_TAC[] >>
      disch_then (qspec_then `vs'` mp_tac) >> ASM_REWRITE_TAC[]) >>
  (* Target resolution is explicit; keep the symbolic map context. *)
  qpat_x_assum `offset_to_pc = build_offset_to_pc prog` kall_tac >>
  Cases_on `vs.vs_outcomes = [] /\
    MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]`
  >- suspend "exhausted_call" >>
  imp_res_tac step_inst_abort_opcodes >>
  gvs[]
  >- suspend "revert"
  >- suspend "invalid"
  >- (
    (* ASSERT_UNREACHABLE — maps to
       [SOPushLabel end_lbl; SOEmit "JUMPI"; SOEmit "INVALID"; SOLabel end_lbl]
       where end_lbl = fresh_label "reachable" ps.

       Abort path (cond=0w):
         After prefix: cond_val=0w on TOS.
         1. AsmPushLabel end_lbl => pushes n2w off. Stack: [n2w off; 0w; rest]
         2. AsmOp "JUMPI" => cond=0w => falls through. PC -> INVALID.
         3. AsmOp "INVALID" => AsmFault (s with as_returndata := [])
         Label end_lbl not reached (only for the OK/non-abort path).

       Self-contained: end_lbl is within the same instruction's plan,
       no cross-block dependency. *)
    suspend "assert_unreachable"
  )
  >- suspend "create"
  >- suspend "create2"
  >> suspend "returndatacopy"
QED

Resume gen_inst_abort_sim_reloc[revert]:
  (* Decompose step_inst REVERT *)
  drule_all step_inst_revert_abort >> strip_tac >> gvs[] >>
  (* inst.inst_outputs = [] via inst_wf + REVERT opcode *)
  `inst.inst_outputs = ([] : string list)` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_opcode` >> fs[]) >>
  (* gen_inst_terminal_setup_strong -> AsmOK at prefix end *)
  qspecl_then [`fuel`, `ctx`, `label_offsets`, `offset_to_pc`, `prog`,
    `liveness`, `dfg`, `cfg`, `fn`, `inst`, `next_liveness`,
    `is_halting`, `next_is_term`, `bb_label`, `ps`, `vs`, `as`,
    `ops`, `ps'`, `"REVERT"`] mp_tac gen_inst_terminal_setup_strong >>
  (impl_tac >- (
    rpt conj_tac >> gvs[] >> TRY EVAL_TAC >> gvs[]
  )) >>
  strip_tac >>
  (* Get operand values on asm stack *)
  qpat_x_assum `!st_mid. venom_asm_rel _ _ _ st_mid ==> _` mp_tac >>
  qpat_assum `ops = _` (fn th => PURE_REWRITE_TAC[th]) >>
  simp[rich_listTheory.FRONT_APPEND] >>
  disch_then (qspec_then `st'` mp_tac) >>
  (impl_tac >- ASM_REWRITE_TAC[]) >>
  simp[compute_operands_def, python_stack_operands_def,
       ir_specific_operand_order_def] >>
  strip_tac >>
  (* Derive stack shape off_val :: sz_val :: rest *)
  SUBGOAL_THEN
    ``?rest_stk. (st':asm_state).as_stack = off_val :: sz_val :: rest_stk``
    STRIP_ASSUME_TAC
  THENL [
    Cases_on `st'.as_stack` >> gvs[] >>
    Cases_on `t` >> gvs[] >>
    qpat_x_assum `!i. i < 2 ==> _`
      (fn th => mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th)) >>
    simp[],
    ALL_TAC] >>
  (* Extract memory_rel from venom_asm_rel *)
  `memory_rel (apply_prefix_ops initial_fmp label_offsets prefix_ops ps).ps_alloc
              vs.vs_memory st'.as_memory` by
    fs[venom_asm_rel_def] >>
  (* Terminal REVERT step *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`, `st'`,
    `off_val`, `sz_val`, `rest_stk`,
    `apply_prefix_ops initial_fmp label_offsets prefix_ops ps`, `vs`]
    mp_tac terminal_revert_step >>
  (impl_tac >- (
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (match_mp_tac (GEN_ALL venom_asm_rel_terminal) >>
        qexists_tac `label_offsets` >>
        qexists_tac `apply_prefix_ops initial_fmp label_offsets prefix_ops ps` >>
        first_assum ACCEPT_TAC)
    >- (rpt strip_tac >>
        `(apply_prefix_ops initial_fmp label_offsets prefix_ops ps).ps_alloc.sa_spill_base =
         ps.ps_alloc.sa_spill_base` by simp[apply_prefix_ops_spill_base] >>
        decide_tac)
  )) >> strip_tac >>
  (* Compose prefix AsmOK + terminal AsmRevert *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`,
    `LENGTH (execute_plan initial_fmp ops) - 1`, `1`, `as`, `st'`, `st''`]
    mp_tac asm_steps_compose_revert >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexistsl_tac [`LENGTH (execute_plan initial_fmp ops) - 1 + 1`, `st''`] >>
  simp[]
QED

Resume gen_inst_abort_sim_reloc[invalid]:
  (* INVALID: generate_inst_plan -> generate_regular_inst_plan *)
  `generate_regular_inst_plan liveness dfg cfg fn inst
     next_liveness is_halting next_is_term bb_label ps = (ops, ps')` by
    (qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[generate_inst_plan_def] >>
     `~is_pre_codegen_opcode INVALID` by EVAL_TAC >> simp[]) >>
  `inst.inst_outputs = []` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_opcode` >> fs[]) >>
  (* INVALID: abort state clears returndata *)
  `a = ExHalt_abort /\
   vs' = vs with <| vs_returndata := []; vs_halted := T |>` by
    (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
     simp[Once step_inst_def] >>
     qpat_x_assum `inst.inst_opcode = INVALID`
       (fn th => assume_tac th >> PURE_REWRITE_TAC[th]) >>
     simp[is_terminator_def] >>
     ONCE_REWRITE_TAC[step_inst_base_def] >>
     qpat_x_assum `inst.inst_opcode = INVALID`
       (fn th => PURE_REWRITE_TAC[th]) >>
     simp[halt_state_def, set_returndata_def]) >>
  gvs[] >>
  (* Use gen_inst_terminal_setup to get AsmOK intermediate *)
  qspecl_then [`fuel`, `ctx`, `label_offsets`, `offset_to_pc`, `prog`,
    `liveness`, `dfg`, `cfg`, `fn`, `inst`, `next_liveness`,
    `is_halting`, `next_is_term`, `bb_label`, `ps`, `vs`, `as`,
    `ops`, `ps'`, `"INVALID"`] mp_tac gen_inst_terminal_setup >>
  (impl_tac >- (
    rpt conj_tac >> gvs[] >> TRY EVAL_TAC >> gvs[]
  )) >>
  strip_tac >>
  (* Terminal INVALID step — specialize lo/o2pc *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`, `st'`, `vs`]
    mp_tac terminal_invalid_step >>
  (impl_tac >- simp[]) >> strip_tac >>
  (* Compose prefix AsmOK + terminal AsmFault *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`,
    `LENGTH (execute_plan initial_fmp ops) - 1`, `1`, `as`, `st'`, `st''`]
    mp_tac asm_steps_compose_fault >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexistsl_tac [`LENGTH (execute_plan initial_fmp ops) - 1 + 1`, `st''`] >>
  simp[]
QED

Resume gen_inst_abort_sim_reloc[exhausted_call]:
  qpat_x_assum `vs.vs_outcomes = [] /\ _` strip_assume_tac >>
  drule_all step_inst_exhausted_call_abort >> strip_tac >> gvs[] >>
  `?pre name tail mid.
    venom_to_evm_name inst.inst_opcode = SOME name /\
    ops = pre ++ SOEmit name :: tail /\
    asm_steps label_offsets offset_to_pc prog
      (LENGTH (execute_plan initial_fmp pre)) as = AsmOK mid /\
    venom_asm_rel label_offsets (apply_prefix_ops initial_fmp label_offsets pre ps) vs mid /\
    asm_block_at prog mid.as_pc (execute_plan initial_fmp (SOEmit name :: tail)) /\
    LENGTH (compute_operands inst) <= LENGTH mid.as_stack /\
    (!i. i < LENGTH (compute_operands inst) ==>
      eval_operand (EL i (REVERSE (compute_operands inst))) vs = SOME (EL i mid.as_stack))` by
    (irule create_plan_aligned_prefix_setup >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  `REVERSE (compute_operands inst) = inst.inst_operands` by
    gvs[MEM, inst_wf_def, compute_operands_def, python_stack_operands_def,
        ir_specific_operand_order_def] >>
  `mid.as_stack = vals ++ DROP (LENGTH inst.inst_operands) mid.as_stack` by
    (irule evaluated_aligned_stack >> conj_tac
     >- metis_tac[LENGTH_REVERSE] >>
     qexists_tac `vs` >> metis_tac[LENGTH_REVERSE]) >>
  `LENGTH vals = LENGTH inst.inst_operands` by
    metis_tac[eval_operands_indexed] >>
  `MEM (name,LENGTH vals)
    [("CALL",7); ("STATICCALL",6); ("DELEGATECALL",6);
     ("CREATE",3); ("CREATE2",4)]` by
    gvs[MEM, venom_to_evm_name_def, inst_wf_def] >>
  `mid.as_outcomes = [] /\ venom_asm_terminal_rel vs mid` by
    fs[venom_asm_rel_def, venom_asm_terminal_rel_def] >>
  `asm_block_at prog mid.as_pc [AsmOp name]` by
    (qpat_x_assum `asm_block_at _ mid.as_pc _` mp_tac >>
     simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons,
          asm_block_at_def] >> strip_tac >>
     first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  drule_all terminal_exhausted_call_fault_step >>
  disch_then (qspecl_then [`offset_to_pc`, `label_offsets`] strip_assume_tac) >>
  irule_at Any asm_steps_compose_fault >>
  goal_assum (drule_at Any) >> metis_tac[]
QED

Resume gen_inst_abort_sim_reloc[create]:
  `?pre name tail mid.
    venom_to_evm_name inst.inst_opcode = SOME name /\
    ops = pre ++ SOEmit name :: tail /\
    asm_steps label_offsets offset_to_pc prog
      (LENGTH (execute_plan initial_fmp pre)) as = AsmOK mid /\
    venom_asm_rel label_offsets (apply_prefix_ops initial_fmp label_offsets pre ps) vs mid /\
    asm_block_at prog mid.as_pc (execute_plan initial_fmp (SOEmit name :: tail)) /\
    LENGTH (compute_operands inst) <= LENGTH mid.as_stack /\
    (!i. i < LENGTH (compute_operands inst) ==>
      eval_operand (EL i (REVERSE (compute_operands inst))) vs = SOME (EL i mid.as_stack))` by
    (irule create_plan_aligned_prefix_setup >>
     goal_assum (drule_at Any) >> simp[MEM] >> metis_tac[]) >>
  drule_all step_inst_create_abort >> strip_tac >>
  qpat_x_assum `!st_mid. venom_asm_rel _ _ _ _ ==> _` kall_tac >>
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` kall_tac >>
  qpat_x_assum `prefix_spill_wf _ _ _ _` kall_tac >>
  qpat_x_assum `asm_block_at _ as.as_pc _` kall_tac >>
  qpat_x_assum `venom_asm_rel _ ps vs as` kall_tac >>
  gvs[compute_operands_def, python_stack_operands_def, ir_specific_operand_order_def,
      venom_to_evm_name_def] >>
  qpat_assum `!i. i < 3 ==> _` (qspec_then `0` assume_tac) >>
  qpat_assum `!i. i < 3 ==> _` (qspec_then `1` assume_tac) >>
  qpat_x_assum `!i. i < 3 ==> _` (qspec_then `2` assume_tac) >>
  `?rest. mid.as_stack = value :: offset :: sz :: rest` by
    (Cases_on `mid.as_stack` >> gvs[] >>
     rename1 `3 <= SUC (LENGTH rest1)` >>
     Cases_on `rest1` >> gvs[] >>
     rename1 `3 <= SUC (SUC (LENGTH rest2))` >>
     Cases_on `rest2` >> gvs[]) >>
  `venom_asm_terminal_rel vs mid` by
    metis_tac[venom_asm_rel_terminal] >>
  `asm_block_at prog mid.as_pc [AsmOp "CREATE"]` by
    (qpat_x_assum `asm_block_at _ mid.as_pc _` mp_tac >>
     simp[execute_plan_def, exec_stack_op_def] >>
     simp[asm_block_at_cons, asm_block_at_def]) >>
  drule_all terminal_create_fault_step >>
  disch_then (qspecl_then [`label_offsets`, `offset_to_pc`] strip_assume_tac) >>
  irule_at Any asm_steps_compose_fault >>
  goal_assum (drule_at Any) >>
  metis_tac[]
QED

Resume gen_inst_abort_sim_reloc[create2]:
  `?pre name tail mid.
    venom_to_evm_name inst.inst_opcode = SOME name /\
    ops = pre ++ SOEmit name :: tail /\
    asm_steps label_offsets offset_to_pc prog
      (LENGTH (execute_plan initial_fmp pre)) as = AsmOK mid /\
    venom_asm_rel label_offsets (apply_prefix_ops initial_fmp label_offsets pre ps) vs mid /\
    asm_block_at prog mid.as_pc (execute_plan initial_fmp (SOEmit name :: tail)) /\
    LENGTH (compute_operands inst) <= LENGTH mid.as_stack /\
    (!i. i < LENGTH (compute_operands inst) ==>
      eval_operand (EL i (REVERSE (compute_operands inst))) vs = SOME (EL i mid.as_stack))` by
    (irule create_plan_aligned_prefix_setup >>
     goal_assum (drule_at Any) >> simp[MEM] >> metis_tac[]) >>
  drule_all step_inst_create2_abort >> strip_tac >>
  qpat_x_assum `!st_mid. venom_asm_rel _ _ _ _ ==> _` kall_tac >>
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` kall_tac >>
  qpat_x_assum `prefix_spill_wf _ _ _ _` kall_tac >>
  qpat_x_assum `asm_block_at _ as.as_pc _` kall_tac >>
  qpat_x_assum `venom_asm_rel _ ps vs as` kall_tac >>
  gvs[compute_operands_def, python_stack_operands_def, ir_specific_operand_order_def,
      venom_to_evm_name_def] >>
  qpat_assum `!i. i < 4 ==> _` (qspec_then `0` assume_tac) >>
  qpat_assum `!i. i < 4 ==> _` (qspec_then `1` assume_tac) >>
  qpat_assum `!i. i < 4 ==> _` (qspec_then `2` assume_tac) >>
  qpat_x_assum `!i. i < 4 ==> _` (qspec_then `3` assume_tac) >>
  `?rest. mid.as_stack = value :: offset :: sz :: salt :: rest` by
    (Cases_on `mid.as_stack` >> gvs[] >>
     rename1 `4 <= SUC (LENGTH rest1)` >>
     Cases_on `rest1` >> gvs[] >>
     rename1 `4 <= SUC (SUC (LENGTH rest2))` >>
     Cases_on `rest2` >> gvs[] >>
     rename1 `4 <= SUC (SUC (SUC (LENGTH rest3)))` >>
     Cases_on `rest3` >> gvs[]) >>
  `venom_asm_terminal_rel vs mid` by
    metis_tac[venom_asm_rel_terminal] >>
  `asm_block_at prog mid.as_pc [AsmOp "CREATE2"]` by
    (qpat_x_assum `asm_block_at _ mid.as_pc _` mp_tac >>
     simp[execute_plan_def, exec_stack_op_def] >>
     simp[asm_block_at_cons, asm_block_at_def]) >>
  drule_all terminal_create2_fault_step >>
  disch_then (qspecl_then [`label_offsets`, `offset_to_pc`] strip_assume_tac) >>
  irule_at Any asm_steps_compose_fault >>
  goal_assum (drule_at Any) >>
  metis_tac[]
QED

Resume gen_inst_abort_sim_reloc[returndatacopy]:
  (* Decompose step_inst RETURNDATACOPY *)
  drule_all step_inst_returndatacopy_abort >> strip_tac >> gvs[] >>
  (* inst.inst_outputs = [] via inst_wf + RETURNDATACOPY *)
  `inst.inst_outputs = ([] : string list)` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_opcode` >> fs[]) >>
  (* gen_inst_terminal_setup_strong -> AsmOK at prefix end *)
  qspecl_then [`fuel`, `ctx`, `label_offsets`, `offset_to_pc`, `prog`,
    `liveness`, `dfg`, `cfg`, `fn`, `inst`, `next_liveness`,
    `is_halting`, `next_is_term`, `bb_label`, `ps`, `vs`, `as`,
    `ops`, `ps'`, `"RETURNDATACOPY"`] mp_tac gen_inst_terminal_setup_strong >>
  (impl_tac >- (
    rpt conj_tac >> gvs[] >> TRY EVAL_TAC >> gvs[]
  )) >>
  strip_tac >>
  (* Get operand values on asm stack *)
  qpat_x_assum `!st_mid. venom_asm_rel _ _ _ st_mid ==> _` mp_tac >>
  qpat_assum `ops = _` (fn th => PURE_REWRITE_TAC[th]) >>
  simp[rich_listTheory.FRONT_APPEND] >>
  disch_then (qspec_then `st'` mp_tac) >>
  (impl_tac >- ASM_REWRITE_TAC[]) >>
  simp[compute_operands_def, python_stack_operands_def,
       ir_specific_operand_order_def] >>
  strip_tac >>
  (* Derive stack shape dest :: src :: sz :: rest *)
  SUBGOAL_THEN
    ``?rest_stk. (st':asm_state).as_stack =
       dest_val :: src_val :: sz_val :: rest_stk``
    STRIP_ASSUME_TAC
  THENL [
    Cases_on `st'.as_stack` >> gvs[] >>
    Cases_on `t` >> gvs[] >>
    Cases_on `t'` >> gvs[] >>
    qpat_x_assum `!i. i < 3 ==> _`
      (fn th => mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th) >>
                mp_tac (Q.SPEC `2` th)) >>
    simp[],
    ALL_TAC] >>
  (* Terminal RETURNDATACOPY fault step *)
  `st'.as_returndata = vs.vs_returndata` by
    (qpat_x_assum `venom_asm_rel _ _ _ st'` mp_tac >>
     PURE_REWRITE_TAC[venom_asm_rel_def] >> strip_tac >> ASM_REWRITE_TAC[]) >>
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`, `st'`,
    `dest_val`, `src_val`, `sz_val`, `rest_stk`, `vs`]
    mp_tac terminal_returndatacopy_fault_step >>
  (impl_tac >- (
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (match_mp_tac (GEN_ALL venom_asm_rel_terminal) >>
        qexists_tac `label_offsets` >>
        qexists_tac `apply_prefix_ops initial_fmp label_offsets prefix_ops ps` >>
        first_assum ACCEPT_TAC)
  )) >> strip_tac >>
  (* Compose prefix AsmOK + terminal AsmFault *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`,
    `LENGTH (execute_plan initial_fmp ops) - 1`, `1`, `as`, `st'`, `st''`]
    mp_tac asm_steps_compose_fault >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexistsl_tac [`LENGTH (execute_plan initial_fmp ops) - 1 + 1`, `st''`] >>
  simp[]
QED

Resume gen_inst_abort_sim_reloc[assert_unreachable]:
  (* Decompose step_inst *)
  qspecl_then [`fuel`, `ctx`, `inst`, `vs`, `a`, `vs'`]
    mp_tac step_inst_assert_unreachable_abort >>
  (impl_tac >- fs[]) >> strip_tac >> gvs[] >>
  (* inst.inst_outputs = [], compute_operands *)
  `inst.inst_outputs = ([] : string list)` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_opcode` >> fs[]) >>
  `compute_operands inst = [cond_op]` by
    simp[compute_operands_def, python_stack_operands_def,
         ir_specific_operand_order_def] >>
  (* Unfold generate_inst_plan *)
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_inst_plan_def, generate_regular_inst_plan_def,
       LET_THM, compute_operands_def] >>
  PURE_REWRITE_TAC[EVAL ``is_pre_codegen_opcode ASSERT_UNREACHABLE``,
    EVAL ``is_commutative ASSERT_UNREACHABLE``] >> simp[] >>
  pairarg_tac >> simp[] >>
  pairarg_tac >> simp[] >>
  simp[generate_emit_ops_def, venom_to_evm_name_def, LET_THM] >>
  Cases_on `fresh_label "reachable"
    (ps4 with ps_stack := stack_pop 1 ps4.ps_stack)` >>
  simp[] >> strip_tac >> gvs[] >>
  rename1 `fresh_label _ _ = (end_lbl, _)` >>
  (* prefix_wf and EVERY is_prefix_op for input_ops ++ reorder_ops *)
  `prefix_wf label_offsets (LENGTH ps.ps_stack)
     (input_ops ++ reorder_ops) /\
   EVERY is_prefix_op (input_ops ++ reorder_ops)` by
    suspend "prefix_wf" >>
  (* prefix_spill_wf initial_fmp *)
  `prefix_spill_wf initial_fmp label_offsets (input_ops ++ reorder_ops) ps` by (
    qpat_x_assum `prefix_spill_wf initial_fmp _ (FRONT _) _` mp_tac >>
    rewrite_tac[rich_listTheory.FRONT_APPEND, NOT_NIL_CONS] >>
    metis_tac[prefix_spill_wf_prefix]) >>
  (* prefix_sim *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`, `ps`, `vs`, `as`,
    `input_ops ++ reorder_ops`,
    `[SOPushLabel end_lbl; SOEmit "JUMPI";
      SOEmit "INVALID"; SOLabel end_lbl]`]
    mp_tac prefix_sim >>
  (impl_tac >- fs[]) >> strip_tac >>
  (* HD st_mid.as_stack = 0w *)
  `HD st_mid.as_stack = 0w` by suspend "hd_zero" >>
  (* FLOOKUP label_offsets end_lbl *)
  `IS_SOME (FLOOKUP label_offsets end_lbl)` by (
    qpat_x_assum `!lbl. MEM (AsmPushLabel lbl) _ ==> _`
      (qspec_then `end_lbl` mp_tac) >>
    simp[execute_plan_def, exec_stack_op_def]) >>
  `?off. FLOOKUP label_offsets end_lbl = SOME off` by
    (Cases_on `FLOOKUP label_offsets end_lbl` >> fs[]) >>
  (* st_mid.as_stack = 0w :: rest *)
  `st_mid.as_stack = 0w :: TL st_mid.as_stack` by
    suspend "as_stack_decompose" >>
  (* terminal_pushlabel_jumpi_invalid *)
  `venom_asm_terminal_rel vs st_mid` by (
    irule venom_asm_rel_terminal >>
    Q.EXISTS_TAC `label_offsets` >>
    Q.EXISTS_TAC `apply_prefix_ops initial_fmp label_offsets
      (input_ops ++ reorder_ops) ps` >>
    first_assum ACCEPT_TAC) >>
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`, `st_mid`,
    `end_lbl`, `off`, `TL st_mid.as_stack`, `vs`]
    mp_tac terminal_pushlabel_jumpi_invalid >>
  (impl_tac >- (
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_x_assum `asm_block_at _ st_mid.as_pc (execute_plan initial_fmp _)` mp_tac >>
    simp[execute_plan_def, exec_stack_op_def])) >> strip_tac >>
  (* Compose *)
  qspecl_then [`label_offsets`, `offset_to_pc`, `prog`,
    `LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops))`, `3`,
    `as`, `st_mid`] mp_tac asm_steps_compose_fault >>
  disch_then (qspec_then `st'` mp_tac) >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  Q.EXISTS_TAC
    `LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops)) + 3` >>
  Q.EXISTS_TAC `st'` >>
  simp[halt_state_def, set_returndata_def]
QED

(* prefix_wf: emit_input_plan + reorder_plan both produce prefix_wf ops *)
Resume gen_inst_abort_sim_reloc[prefix_wf]:
  (* emit_input_plan gives prefix_wf for input_ops *)
  `prefix_wf label_offsets (LENGTH ps.ps_stack) input_ops /\
   prefix_end_len label_offsets (LENGTH ps.ps_stack) input_ops =
   LENGTH ps1.ps_stack` by (
    qspecl_then [`[cond_op]`, `ASSERT_UNREACHABLE`,
                 `next_liveness`, `ps`, `label_offsets`]
      mp_tac emit_input_plan_wf_len >>
    simp[]) >>
  (* reorder_plan gives prefix_wf for reorder_ops *)
  `prefix_wf label_offsets (LENGTH ps1.ps_stack) reorder_ops` by (
    qspecl_then [`dfg`, `[cond_op]`, `ps1`, `label_offsets`]
      mp_tac (delet reorder_plan_wf_len) >>
    simp[]) >>
  conj_tac
  >- (qspecl_then [`input_ops`, `reorder_ops`, `label_offsets`,
        `LENGTH ps.ps_stack`] mp_tac prefix_wf_append >>
      (impl_tac >- fs[]) >> simp[])
  >> (imp_res_tac prefix_wf_every_prefix_op >> fs[EVERY_APPEND])
QED

(* hd_zero: cond_op value (0w) is at HD of asm stack after prefix.
   Uses input alignment and the singleton reorder value theorem. *)
Resume gen_inst_abort_sim_reloc[hd_zero]:
  (* emit_input_plan for single operand = emit_one_input *)
  `emit_one_input ASSERT_UNREACHABLE next_liveness cond_op ps =
   (input_ops, ps1)` by (
    qpat_x_assum `emit_input_plan _ _ _ _ = _` mp_tac >>
    rewrite_tac[emit_input_plan_def, LET_THM] >>
    CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >>
    `operand_vars [] = []` by EVAL_TAC >>
    simp[] >> metis_tac[pairTheory.PAIR]) >>
  (* prefix_spill_wf initial_fmp for input_ops *)
  `prefix_spill_wf initial_fmp label_offsets input_ops ps` by (
    match_mp_tac prefix_spill_wf_prefix >>
    Q.EXISTS_TAC `reorder_ops` >> first_assum ACCEPT_TAC) >>
  suspend "main"
QED

Resume gen_inst_abort_sim_reloc[main]:
  (* emit_one_input alignment *)
  `(apply_prefix_ops initial_fmp label_offsets input_ops ps).ps_stack = ps1.ps_stack /\
   (apply_prefix_ops initial_fmp label_offsets input_ops ps).ps_spilled = ps1.ps_spilled`
  by (
    match_mp_tac emit_one_input_ss_align_from_spill_wf >>
    Q.EXISTS_TAC `ASSERT_UNREACHABLE` >>
    Q.EXISTS_TAC `next_liveness` >>
    Q.EXISTS_TAC `cond_op` >>
    rpt conj_tac
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- simp[]
    >- (rpt strip_tac >> gvs[is_var_operand_def])) >>
  (* plan_stack_rel from venom_asm_rel *)
  `plan_stack_rel label_offsets vs
    (apply_prefix_ops initial_fmp label_offsets (input_ops ++ reorder_ops) ps).ps_stack
    st_mid.as_stack` by
    (qpat_x_assum `venom_asm_rel _ (apply_prefix_ops initial_fmp _ _ _) _ st_mid`
       mp_tac >> simp[venom_asm_rel_def]) >>
  (* connect to reorder via alignment *)
  `(apply_prefix_ops initial_fmp label_offsets (input_ops ++ reorder_ops) ps).ps_stack =
   (apply_prefix_ops initial_fmp label_offsets reorder_ops ps1).ps_stack` by (
    rewrite_tac[apply_prefix_ops_append] >>
    irule (cj 1 apply_prefix_ops_ext_stack_spilled) >>
    conj_tac >> first_assum ACCEPT_TAC) >>
  (* depth bound via emit_one_input_on_stack *)
  qspecl_then [`ASSERT_UNREACHABLE`, `next_liveness`, `cond_op`, `ps`,
               `input_ops`, `ps1`] mp_tac emit_one_input_on_stack >>
  simp[] >> (impl_tac
  >- (strip_tac >>
      Cases_on `FLOOKUP ps.ps_spilled cond_op`
      >- (qpat_x_assum `is_var_operand cond_op ==> _` mp_tac >>
          simp[] >> strip_tac >>
          Q.EXISTS_TAC `d` >> simp[] >>
          first_x_assum match_mp_tac >> simp[])
      >> (disj2_tac >> simp[]))) >> strip_tac >>
  `~is_var_operand cond_op \/ FLOOKUP ps1.ps_spilled cond_op = NONE` by
    metis_tac[emit_single_input_not_spilled] >>
  `st_mid.as_stack <> []` by (
    `1 <= LENGTH ps4.ps_stack` by (
      drule_at (Pat `reorder_plan _ _ _ = _`) reorder_plan_target_length >>
      simp[]) >>
    `LENGTH st_mid.as_stack = LENGTH ps4.ps_stack` by (
      qpat_x_assum `LENGTH st_mid.as_stack = _` mp_tac >>
      rewrite_tac[prefix_end_len_append] >>
      qspecl_then [`dfg`, `[cond_op]`, `ps1`, `label_offsets`]
        mp_tac (delet reorder_plan_wf_len) >>
      qspecl_then [`[cond_op]`, `ASSERT_UNREACHABLE`,
                   `next_liveness`, `ps`, `label_offsets`]
        mp_tac emit_input_plan_wf_len >>
      simp[]) >>
    Cases_on `st_mid.as_stack` >> fs[]) >>
  (* reorder puts cond_op value at TOS *)
  `cond_op <> dead_stack_marker /\
   (!at. operand_equiv dfg cond_op at ==> at <> dead_stack_marker)` by
    metis_tac[] >>
  `!at. (MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled) /\
    operand_equiv dfg cond_op at ==>
    operand_val vs label_offsets cond_op = operand_val vs label_offsets at` by
    (drule_at (Pat `emit_one_input _ _ _ _ = _`)
       emit_one_input_inventory_subset >> metis_tac[]) >>
  `operand_val vs label_offsets cond_op = SOME (HD st_mid.as_stack)` by (
    qspecl_then [`dfg`, `cond_op`, `ps1`, `reorder_ops`, `ps4`,
                 `label_offsets`, `vs`, `st_mid.as_stack`]
      mp_tac reorder_single_op_val_on_tos >> simp[] >> metis_tac[]) >>
  (* conclude *)
  gvs[]
QED

(* as_stack_decompose: nonempty + HD = 0w implies list decomposition.
   Depends on plan_stack_rel nonempty from the applied plan state. *)
Resume gen_inst_abort_sim_reloc[as_stack_decompose]:
  (* prefix_end_len chain: input part *)
  `prefix_end_len label_offsets (LENGTH ps.ps_stack) input_ops =
   LENGTH ps1.ps_stack` by (
    qspecl_then [`[cond_op]`, `ASSERT_UNREACHABLE`,
                 `next_liveness`, `ps`, `label_offsets`]
      mp_tac emit_input_plan_wf_len >>
    simp[]) >>
  (* prefix_end_len chain: reorder part *)
  `prefix_end_len label_offsets (LENGTH ps1.ps_stack) reorder_ops =
   LENGTH ps4.ps_stack` by (
    qspecl_then [`dfg`, `[cond_op]`, `ps1`, `label_offsets`]
      mp_tac (delet reorder_plan_wf_len) >>
    simp[]) >>
  `1 <= LENGTH ps4.ps_stack` by
    (drule_at (Pat `reorder_plan _ _ _ = _`) reorder_plan_target_length >> simp[]) >>
  (* Chain: LENGTH st_mid.as_stack = LENGTH ps4.ps_stack *)
  `LENGTH st_mid.as_stack = LENGTH ps4.ps_stack` by
    fs[prefix_end_len_append] >>
  (* Conclude *)
  Cases_on `st_mid.as_stack` >> fs[]
QED

Finalise gen_inst_abort_sim_reloc;

Theorem gen_inst_abort_sim:
  !fuel ctx label_offsets offset_to_pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps vs as ops ps' a.
    label_offsets = SND (compute_label_offsets prog) /\
    offset_to_pc = build_offset_to_pc prog /\
    codegen_ready_fn fn /\
    (* INVOKE runs the callee; its terminal cases are the function
       induction's, which has the callee's simulation as hypothesis. *)
    inst.inst_opcode <> INVOKE /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    ~is_param_opcode inst.inst_opcode /\
    (* EVM compatibility: pipeline obligation *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth: plan_state invariant *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Label resolution: pipeline obligation from compute_label_offsets *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP label_offsets l)) /\
    (* All AsmPushLabel in the executed plan have resolved labels.
       Pipeline obligation: compute_label_offsets covers all labels in program. *)
    (!lbl. MEM (AsmPushLabel lbl) (execute_plan initial_fmp ops) ==>
           IS_SOME (FLOOKUP label_offsets lbl)) /\
    (* ASSERT's failure branch jumps to the shared revert postamble that
       codegen appends after the functions' code (context_plan_ops). *)
    (inst.inst_opcode = ASSERT ==>
     ?off pc. FLOOKUP label_offsets "revert" = SOME off /\
              off < dimword (:256) /\
              FLOOKUP offset_to_pc off = SOME pc /\
              asm_block_at prog pc (execute_plan initial_fmp revert_postamble)) /\
    (* Provable from generate_inst_plan output (needs new lemma) *)
    prefix_spill_wf initial_fmp label_offsets (FRONT ops) ps /\
    (* Spill offsets are non-overlapping.
       Dischargeable from spill_alloc_wf invariant maintained by plan_state. *)
    (!op1 off1 op2 off2.
       FLOOKUP ps.ps_spilled op1 = SOME off1 /\
       FLOOKUP ps.ps_spilled op2 = SOME off2 /\
       op1 <> op2 ==> off1 + 32 <= off2 \/ off2 + 32 <= off1) /\
    (* After prefix execution, operand values are on the asm stack.
       Plan stacks are bottom-first while assembly stacks are top-first.
       Not for ASSERT and ASSERT_UNREACHABLE: their FRONT ops ends with the
       label push of the failure branch, and their proofs locate the
       condition themselves. *)
    (~MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE] ==>
     !st_mid. venom_asm_rel label_offsets
        (apply_prefix_ops initial_fmp label_offsets (FRONT ops) ps) vs st_mid ==>
      LENGTH (compute_operands inst) <= LENGTH st_mid.as_stack /\
      !i. i < LENGTH (compute_operands inst) ==>
        eval_operand (EL i (REVERSE (compute_operands inst))) vs =
          SOME (EL i st_mid.as_stack)) /\
    (* Label operands have consistent values between eval_operand
       and operand_val (the plan-stack-based evaluation).
       Dischargeable: trivially true when vs.vs_labels = FEMPTY (normal case). *)
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs label_offsets op) /\
    (* DFG operand_equiv is sound: equivalent operands have the same
       runtime value. Dischargeable from DFG construction correctness. *)
    (!op1 op2. MEM op1 (compute_operands inst) /\
               (MEM op2 ps.ps_stack \/ op2 IN FDOM ps.ps_spilled \/
                MEM op2 (compute_operands inst)) /\
               operand_equiv dfg op1 op2 ==>
               operand_val vs label_offsets op1 =
               operand_val vs label_offsets op2) /\
    (* Live source operands cannot be dead markers or their DFG aliases. *)
    (!op. MEM op (compute_operands inst) ==>
       op <> dead_stack_marker /\
       !at. operand_equiv dfg op at ==> at <> dead_stack_marker) /\
    (* RETURN/REVERT: read range below fn_eom (outside spill region).
       Dischargeable: Vyper memory allocator keeps user data below fn_eom. *)
    (!off_v sz_v.
      (inst.inst_opcode = RETURN \/ inst.inst_opcode = REVERT) /\
      eval_operand (EL 0 inst.inst_operands) vs = SOME off_v /\
      eval_operand (EL 1 inst.inst_operands) vs = SOME sz_v ==>
      w2n off_v + w2n sz_v <= ps.ps_alloc.sa_spill_base) /\
    (* Non-spilled Var operands on the stack have depth <= 15.
       Dischargeable: invariant maintained by reduce_depth in input plan. *)
    (!op d. MEM op (compute_operands inst) /\
            is_var_operand op /\
            ~IS_SOME (FLOOKUP ps.ps_spilled op) /\
            stack_get_depth op ps.ps_stack = SOME d ==> d <= 15) /\
    (* Operands are accessible: on stack or spilled.
       Dischargeable from def_dominates_uses + plan_state invariant
       (all defined vars tracked in stack or spills). *)
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
          (?d. stack_get_depth op ps.ps_stack = SOME d) \/
          IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (* Venom aborts at a static frame's state writes; the assembly
       semantics doesn't model static frames yet (S7). *)
    ~vs.vs_call_ctx.cc_static /\
    venom_asm_rel label_offsets ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = Abort a vs' ==>
      ?n as'.
        ((a = Revert_abort /\
          asm_steps label_offsets offset_to_pc prog n as = AsmRevert as') \/
         (a = ExHalt_abort /\
          asm_steps label_offsets offset_to_pc prog n as = AsmFault as')) /\
        venom_asm_terminal_rel vs' as'
Proof
  rpt strip_tac >> drule_all gen_inst_abort_sim_reloc >> simp[]
QED

(* clean_ops_sim moved to cleanOpsSimScript.sml
   (planAlign ancestor breaks prefix_exec_terminal in this file) *)

(* ===== Per-instruction OK simulation helpers ===== *)

(* NOP: state unchanged, 0 asm steps *)
Theorem gen_inst_sim_nop:
  !fuel ctx lo o2pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps vs as ops ps'.
    inst.inst_opcode = NOP /\
    venom_asm_rel lo ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' ==>
      vs' = vs /\ ops = [] /\ ps' = ps /\
      ?n as'.
        asm_steps lo o2pc prog n as = AsmOK as' /\
        venom_asm_rel lo ps' vs' as'
Proof
  rpt strip_tac >>
  (* NOP: generate_inst_plan gives ([], ps) *)
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_inst_plan_def] >> strip_tac >> gvs[] >>
  (* step_inst NOP = OK vs *)
  imp_res_tac step_inst_nop_ok >> gvs[] >>
  qexistsl_tac [`0`, `as`] >> simp[asm_steps_def]
QED

(* PARAM: only vs_vars changes, plan stack/spill unchanged.
   Requires that the output variable is fresh w.r.t. the plan state. *)
Theorem gen_inst_sim_param:
  !fuel ctx lo o2pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label ps vs as ops ps'.
    inst.inst_opcode = PARAM /\
    venom_asm_rel lo ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    (* Fresh output: not on plan stack or in spilled *)
    (!out. MEM out inst.inst_outputs ==>
           ~MEM (Var out) ps.ps_stack /\
           Var out NOTIN FDOM ps.ps_spilled) ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' /\
          inst_memory_safe ps'.ps_alloc inst vs vs' ==>
      ops = [] /\ ps' = ps /\
      ?n as'.
        asm_steps lo o2pc prog n as = AsmOK as' /\
        venom_asm_rel lo ps' vs' as'
Proof
  rpt gen_tac >> strip_tac >>
  (* generate_inst_plan for PARAM gives ([], ps) *)
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_inst_plan_def, is_param_opcode_def] >> strip_tac >> gvs[] >>
  rpt strip_tac >>
  qexistsl [`0`, `as`] >> simp[asm_steps_def] >>
  (* step_inst for PARAM: vs' = update_var out val vs *)
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[step_inst_def, step_inst_base_def] >>
  TRY CASE_TAC >> simp[] >>
  TRY CASE_TAC >> simp[] >>
  TRY CASE_TAC >> simp[] >>
  TRY CASE_TAC >> simp[] >>
  TRY CASE_TAC >> simp[] >>
  TRY CASE_TAC >> simp[] >>
  strip_tac >> gvs[] >>
  (* venom_asm_rel preserved: out is fresh *)
  irule venom_asm_rel_update_var >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> Cases_on `op` >> simp[] >>
      CCONTR_TAC >> gvs[])
  >- (irule MONO_EVERY >>
      Q.EXISTS_TAC `\op. op <> Var h` >>
      conj_tac >- (Cases >> simp[]) >>
      fs[EVERY_MEM] >> metis_tac[])
QED

Theorem step_inst_non_invoke_preserves_initial_fmp:
  !fuel ctx inst s s'.
    inst.inst_opcode <> INVOKE /\
    ~is_terminator inst.inst_opcode /\
    step_inst fuel ctx inst s = OK s' ==>
    s'.vs_initial_fmp = s.vs_initial_fmp
Proof
  rpt strip_tac >>
  gvs[step_inst_non_invoke] >>
  drule step_inst_base_preserves_all >> simp[]
QED

(* The shared ownership contract is strong enough to materialise both ISTORE
   operands and establish the exact-two reorder interface. *)
Theorem istore_input_ownership_ready_probe[local]:
  generated_plan_state_wf spill_base ps /\
  (!op. MEM op [h;h'] /\ is_var_operand op ==>
    (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
    IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  emit_input_plan ISTORE [h;h'] nl ps = (iops,ps1) ==>
  exact_two_planner_ready spill_base h h' ps1
Proof
  rpt strip_tac >>
  qspecl_then [`spill_base`, `ISTORE`, `h`, `h'`, `nl`, `ps`,
                `iops`, `ps1`] mp_tac
    emit_input_plan_two_exact_two_planner_ready >>
  ASM_REWRITE_TAC[] >>
  disch_then match_mp_tac >>
  conj_tac >- metis_tac[generated_plan_state_wf_residual_nil] >>
  rpt strip_tac >>
  qpat_assum `!x. MEM x [h; h'] /\ is_var_operand x ==> _`
    (qspec_then `op` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac
  >- (disj1_tac >> drule stack_get_depth_props >> strip_tac >>
      qpat_assum `stack_peek d ps.ps_stack = op`
        (fn th => rewrite_tac[GSYM th]) >>
      rewrite_tac[stack_peek_def] >> irule EL_MEM >> decide_tac)
  >> disj2_tac >> Cases_on `FLOOKUP ps.ps_spilled op` >>
     gvs[finite_mapTheory.flookup_thm]
QED

Theorem assign_singleton_reorder_shallow[local]:
  !dfg op ps d.
    (~is_var_operand op \/ FLOOKUP ps.ps_spilled op = NONE) /\
    stack_get_depth op ps.ps_stack = SOME d /\ d <= 16 ==>
    reorder_plan dfg [op] ps =
      if d = 0 then ([], ps)
      else if operand_equiv dfg op (stack_peek 0 ps.ps_stack) then
        ([], ps with ps_stack :=
          stack_poke 0 op (stack_poke d (stack_peek 0 ps.ps_stack) ps.ps_stack))
      else ([SOSwap d], ps with ps_stack := stack_swap d ps.ps_stack)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule stack_get_depth_props >> strip_tac >>
  `reorder_plan dfg [op] ps = reorder_one dfg [op] 0 op ps` by
    metis_tac[reorder_plan_single_shallow] >>
  simp[reorder_one_def, stack_get_unfixed_depth_def] >>
  Cases_on `d = 0` >- gvs[] >>
  `0 < LENGTH ps.ps_stack` by decide_tac >>
  simp[do_swap_def] >>
  Cases_on `operand_equiv dfg op (stack_peek 0 ps.ps_stack)` >> simp[]
QED

Theorem assign_singleton_reorder_sim[local]:
  !dfg op ps d rops ps' lo vs st o2pc prog.
    (~is_var_operand op \/ FLOOKUP ps.ps_spilled op = NONE) /\
    stack_get_depth op ps.ps_stack = SOME d /\ d <= 16 /\
    reorder_plan dfg [op] ps = (rops, ps') /\
    op <> dead_stack_marker /\
    (!at. operand_equiv dfg op at ==> at <> dead_stack_marker) /\
    (!at. (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled) /\
       operand_equiv dfg op at ==>
       operand_val vs lo op = operand_val vs lo at) /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp rops) ==>
    ?st'. asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp rops)) st =
            AsmOK st' /\
          venom_asm_rel lo ps' vs st' /\
          st'.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp rops)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `reorder_one dfg [op] 0 op ps = (rops, ps')` by
    metis_tac[reorder_plan_single_shallow] >>
  `prefix_wf lo (LENGTH ps.ps_stack) rops /\
   prefix_spill_wf initial_fmp lo rops ps /\ EVERY is_prefix_op rops` by
    (drule stack_get_depth_props >> strip_tac >>
     drule_all assign_singleton_reorder_shallow >>
     Cases_on `d = 0` >> simp[] >>
     Cases_on `operand_equiv dfg op (stack_peek 0 ps.ps_stack)` >> simp[] >>
     strip_tac >> gvs[prefix_wf_def, stack_op_wf_def,
       prefix_spill_wf_def, spill_op_wf_def, is_prefix_op_def]) >>
  drule_all mixed_prefix_venom_asm_rel >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  qexists_tac `st'` >> simp[] >>
  irule venom_asm_rel_sem_stack_transport >>
  goal_assum $ drule_at Any >>
  `plan_stack_sem_eq lo vs
     (apply_prefix_ops initial_fmp lo rops ps).ps_stack ps'.ps_stack /\
   (apply_prefix_ops initial_fmp lo rops ps).ps_spilled = ps'.ps_spilled /\
   (apply_prefix_ops initial_fmp lo rops ps).ps_alloc.sa_spill_base =
     ps'.ps_alloc.sa_spill_base /\
   (apply_prefix_ops initial_fmp lo rops ps).ps_alloc.sa_next_offset =
     ps'.ps_alloc.sa_next_offset` suffices_by metis_tac[] >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] reorder_one_shallow_sem_align) >>
  qexistsl_tac [`d`, `dfg`, `0`, `op`, `[op]`] >>
  drule stack_get_depth_props >>
  simp[stack_get_unfixed_depth_def] >> metis_tac[]
QED

Theorem assign_preparation_postpop_wf[local]:
  !spill_base ps op nl iops ps1 dfg rops ps4.
    generated_plan_state_wf spill_base ps /\
    emit_input_plan ASSIGN [op] nl ps = (iops, ps1) /\
    1 <= LENGTH ps1.ps_stack /\
    reorder_plan dfg [op] ps1 = (rops, ps4) /\
    (?d. stack_get_depth op ps1.ps_stack = SOME d) ==>
    generated_plan_state_wf spill_base
      (ps4 with ps_stack := stack_pop 1 ps4.ps_stack)
Proof
  rpt gen_tac >> strip_tac >>
  `residual_budget_wf spill_base [] ps` by
    (irule residual_budget_wf_canonical >>
     gvs[generated_plan_state_wf_def]) >>
  `residual_budget_wf spill_base [op] ps1` by
    (gvs[emit_input_plan_one] >>
     drule_all emit_one_input_residual_budget_wf >> simp[]) >>
  `MEM op ps1.ps_stack` by
    (drule stack_get_depth_props >> metis_tac[reorderPreparationInventoryPropsTheory.stack_peek_mem]) >>
  `!x. LIST_ELEM_COUNT x [op] <= LIST_ELEM_COUNT x ps1.ps_stack` by
    (gen_tac >> Cases_on `x = op` >> gvs[LIST_ELEM_COUNT_THM, GSYM LIST_ELEM_COUNT_MEM]) >>
  `plan_state_residual_wf spill_base [op] 1 ps4` by
    (qspecl_then [`spill_base`, `[op]`, `dfg`, `ps1`, `rops`, `ps4`]
       mp_tac reorder_plan_materialised_arranged >> simp[] >>
     metis_tac[]) >>
  mp_tac (Q.SPECL [`spill_base`, `[op]`, `ps4`] plan_state_residual_wf_pop) >>
  simp[generated_plan_state_wf_def]
QED

Theorem assign_input_shallow[local]:
  !op nl ps iops ps1.
    emit_input_plan ASSIGN [op] nl ps = (iops, ps1) /\
    (is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) ==>
    ?d. stack_get_depth op ps1.ps_stack = SOME d /\ d <= 16
Proof
  rpt gen_tac >> strip_tac >>
  gns[emit_input_plan_one] >>
  Cases_on `op` >> gns[is_var_operand_def]
  >- (gvs[emit_one_input_def, is_var_operand_def] >>
      simp[stack_get_depth_push])
  >- (rename1 `Var x` >>
      Cases_on `IS_SOME (FLOOKUP ps.ps_spilled (Var x))`
      >- (drule emit_one_input_restored_depth_zero >>
          simp[is_var_operand_def] >> strip_tac >>
          qexists_tac `0` >> simp[]) >>
      gvs[emit_one_input_def, is_var_operand_def] >>
      Cases_on `MEM x nl` >> gvs[do_dup_def] >>
      drule stack_get_depth_props >> strip_tac >>
      simp[stack_dup_def, GSYM stack_push_def, stack_get_depth_push] >>
      qexists_tac `d` >> simp[])
  >> gvs[emit_one_input_def, is_var_operand_def] >>
     simp[stack_get_depth_push]
QED

Theorem assign_plan_decompose:
  !lv dfg cfg fn inst nl halting term bb ps op out iops ps1 rops ps4.
    inst.inst_opcode = ASSIGN /\ inst.inst_operands = [op] /\
    inst.inst_outputs = [out] /\
    emit_input_plan ASSIGN [op] nl ps = (iops, ps1) /\
    reorder_plan dfg [op] ps1 = (rops, ps4) ==>
    ?pops ps8 opts ps9.
      (if halting then ([], ps4 with ps_stack :=
          stack_push (Var out) (stack_pop 1 ps4.ps_stack))
       else popmany_plan (if MEM out nl then [] else [Var out])
         (ps4 with ps_stack :=
          stack_push (Var out) (stack_pop 1 ps4.ps_stack))) = (pops, ps8) /\
      (if MEM out nl then optimistic_swap_plan dfg inst nl term ps8
       else ([], ps8)) = (opts, ps9) /\
      generate_inst_plan lv dfg cfg fn inst nl halting term bb ps =
        SOME (iops ++ rops ++ pops ++ opts, release_dead_spills nl ps9)
Proof
  rpt gen_tac >> strip_tac >>
  simp[generate_inst_plan_def, is_pre_codegen_opcode_def, is_param_opcode_def,
       is_unlowered_fmp_opcode_def, is_unlowered_internal_call_opcode_def,
       is_raw_fmp_opcode_def, generate_regular_inst_plan_def, compute_operands_def,
       python_stack_operands_def, generate_emit_ops_def,
       venom_to_evm_name_def] >>
  Cases_on `halting` >> Cases_on `MEM out nl` >> simp[] >>
  rpt (pairarg_tac >> gvs[]) >> metis_tac[]
QED

Theorem step_inst_assign_ok:
  !fuel ctx inst vs vs'.
    inst.inst_opcode = ASSIGN /\
    step_inst fuel ctx inst vs = OK vs' ==>
    ?op out v. inst.inst_operands = [op] /\
      inst.inst_outputs = [out] /\ eval_operand op vs = SOME v /\
      vs' = update_var out v vs
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[Once step_inst_def] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  simp[] >>
  gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem assign_input_sim[local]:
  !op nl ps iops ps1 lo o2pc prog vs st.
    emit_input_plan ASSIGN [op] nl ps = (iops, ps1) /\
    (is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. op = Label l ==> IS_SOME (FLOOKUP lo l)) /\
    (!off. MEM (SORestore off) iops ==> off < dimword(:256)) /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp iops) ==>
    ?st1.
      asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp iops)) st =
        AsmOK st1 /\
      venom_asm_rel lo ps1 vs st1 /\
      st1.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp iops)
Proof
  rpt gen_tac >> strip_tac >>
  gns[emit_input_plan_one] >>
  reverse (Cases_on `is_var_operand op /\ IS_SOME (FLOOKUP ps.ps_spilled op)`)
  >- (`!v dist. op = Var v /\
          stack_get_depth (Var v) ps.ps_stack = SOME dist ==> dist <= 15` by
        (rpt strip_tac >> gvs[is_var_operand_def] >> metis_tac[]) >>
      once_rewrite_tac[ADD_COMM] >>
      irule (Q.SPEC `ASSIGN` emit_one_input_sim) >>
      simp[] >> qexistsl_tac [`nl`, `op`, `ps`] >> simp[] >>
      Cases_on `FLOOKUP ps.ps_spilled op` >> gvs[]) >>
  Cases_on `op` >> gvs[is_var_operand_def] >>
  rename1 `Var x` >>
  Cases_on `FLOOKUP ps.ps_spilled (Var x)` >> gvs[] >>
  rename1 `FLOOKUP ps.ps_spilled (Var x) = SOME off` >>
  qpat_x_assum `emit_one_input _ _ _ _ = _` mp_tac >>
  simp[emit_one_input_def, is_var_operand_def, do_restore_def,
       stack_get_depth_push, do_dup_def] >>
  reverse (Cases_on `MEM x nl`) >> simp[] >> strip_tac >> gvs[]
  >- (gns[execute_plan_def, exec_stack_op_def] >>
      drule_all restore_op_venom_asm_rel >>
      disch_then (qspec_then `o2pc` strip_assume_tac) >>
      qexists_tac `st'` >> simp[] >>
      irule venom_asm_rel_ps_transfer >>
      goal_assum (drule_at Any) >>
      simp[free_spill_slot_def]) >>
  `asm_block_at prog st.as_pc
      [AsmPush (encode_num_bytes off); AsmOp "MLOAD"] /\
   asm_block_at prog (st.as_pc + 2) [AsmOp (dup_name 1)]` by
    (qpat_x_assum `asm_block_at _ _ _` mp_tac >>
     simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons]) >>
  drule_all restore_op_venom_asm_rel >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  rename1 `asm_steps lo o2pc prog 2 st = AsmOK str` >>
  qmatch_asmsub_abbrev_tac `venom_asm_rel lo psr vs str` >>
  `EVERY is_simple_stack_op [SODup 1] /\
   prefix_wf lo (LENGTH psr.ps_stack) [SODup 1]` by
    simp[is_simple_stack_op_def, prefix_wf_def, stack_op_wf_def,
         stack_push_def, Abbr `psr`] >>
  `asm_block_at prog str.as_pc (execute_plan initial_fmp [SODup 1])` by
    simp[execute_plan_def, exec_stack_op_def] >>
  drule_all simple_prefix_venom_asm_rel >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  rename1 `asm_steps lo o2pc prog _ str = AsmOK std` >>
  qexists_tac `std` >>
  gns[execute_plan_def, exec_stack_op_def] >>
  conj_tac
  >- (drule_all asm_steps_compose_ok >> simp[]) >>
  simp[] >> irule venom_asm_rel_ps_transfer >>
  goal_assum (drule_at Any) >>
  simp[apply_simple_ops_def, apply_simple_op_def, Abbr `psr`,
       free_spill_slot_def, stack_dup_def, stack_peek_def]
QED

(* The regular-opcode case of gen_inst_ok_sim: the plan is
   prefix_ops ++ [SOEmit name] ++ postfix_ops (regular_plan_full_decompose).
   The prefix runs by prefix_sim; the emitted opcode then pops the operands
   that emit_input_plan/reorder_plan left on top of the plan stack and pushes
   the output; the postfix pops dead outputs (popmany_plan), swaps live ones
   (optimistic_swap_plan), and release_dead_spills frees slots.
   Why the two non-structural premises hold the statement up:
   - GAS: asm reads as_gas_readings, which venom_asm_rel does not relate to
     Venom's n2w cc_gas.
   - Reads: memory_rel says nothing inside [sa_spill_base, sa_next_offset), so
     a read there (MLOAD of a live spill slot) differs between the sides.
   Opcodes with venom_to_evm_name = SOME that do not return OK from step_inst
   (STOP, RETURN, REVERT, INVALID, SELFDESTRUCT) are vacuous here. *)
Theorem regular_inst_ok_sim:
  !fuel ctx lo o2pc prog liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label spill_base ps vs as ops ps' name initial_fmp.
    inst.inst_opcode <> INVOKE /\
    inst.inst_opcode <> GAS /\
    (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
    venom_to_evm_name inst.inst_opcode = SOME name /\
    EVERY (\(off,len). len = 0 \/ off + len <= ps'.ps_alloc.sa_spill_base \/
                       ps'.ps_alloc.sa_next_offset <= off \/
                       ps'.ps_alloc.sa_next_offset <= ps'.ps_alloc.sa_spill_base)
      (source_memory_read_ranges inst vs) /\
    generated_plan_state_wf spill_base ps /\
    codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\
    inst_wf inst /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs lo op) /\
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val vs lo op = operand_val vs lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T)
                inst.inst_outputs) /\
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs as /\
    n2w initial_fmp = vs.vs_initial_fmp /\
    generate_regular_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps = (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) /\
    step_inst fuel ctx inst vs = OK vs' /\
    inst_memory_safe ps'.ps_alloc inst vs vs' ==>
      ?n as'.
        asm_steps lo o2pc prog n as = AsmOK as' /\
        venom_asm_rel lo ps' vs' as' /\
        (~is_terminator inst.inst_opcode ==>
         as'.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp ops))
Proof
  rpt strip_tac >>
  drule_all regular_plan_selected_prefix >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `PERM (compute_operands inst) selected` by
    (irule regular_plan_selected_perm >> metis_tac[]) >>
  `LENGTH selected = LENGTH (compute_operands inst)` by metis_tac[sortingTheory.PERM_LENGTH] >>
  `!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled` by
    (rpt strip_tac >>
     qpat_x_assum `!op. MEM op _ /\ is_var_operand op ==> _` drule >>
     simp[] >> strip_tac
     >- (fs[stack_get_depth_def] >> drule stack_find_el >>
         drule planWfTheory.stack_find_bound >>
         metis_tac[MEM_EL, MEM_REVERSE]) >>
     Cases_on `op IN FDOM ps.ps_spilled` >> fs[finite_mapTheory.FLOOKUP_DEF]) >>
  `residual_budget_wf spill_base [] ps` by
    metis_tac[generated_plan_state_wf_residual_nil] >>
  `plan_slots_bounded spill_base ps /\
   spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled` by
    fs[generated_plan_state_wf_def] >>
  `LENGTH (compute_operands inst) <= LENGTH prepared.ps_stack` by gvs[] >>
  `EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) (iops ++ rops)` by
    (simp[] >> irule regular_prefix_segment_address_bounds >>
     qexistsl_tac [`initial_fmp`, `lo`, `name`, `ops`, `popops ++ optops`, `ps`] >>
     gvs[APPEND_ASSOC]) >>
  `asm_block_at prog as.as_pc (execute_plan initial_fmp (iops ++ rops)) /\
   asm_block_at prog (as.as_pc + LENGTH (execute_plan initial_fmp (iops ++ rops)))
     (execute_plan initial_fmp ([SOEmit name] ++ popops ++ optops))` by
    (qpat_x_assum `asm_block_at _ _ _` mp_tac >>
     qpat_x_assum `ops = _` SUBST1_TAC >>
     POP_ASSUM_LIST (K all_tac) >>
     pure_rewrite_tac[execute_plan_append, asm_block_at_append, LENGTH_APPEND,
       APPEND_ASSOC, ADD_ASSOC] >> strip_tac >> asm_rewrite_tac[]) >>
  drule_all selected_prefix_prepared_sim >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  rename1 `venom_asm_rel lo arranged vs mid` >>
  suspend "prepared"
QED

Resume regular_inst_ok_sim[prepared]:
  drule_all emit_input_plan_output_exclusion >> strip_tac >>
  `LENGTH selected <= 17 /\ LENGTH selected <= LENGTH prepared.ps_stack` by decide_tac >>
  drule_all reorder_plan_output_exclusion >> strip_tac >>
  `emitted = arranged with ps_stack :=
    FOLDL (\stk out. stack_push (Var out) stk)
      (stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack) inst.inst_outputs` by
    simp[emit_output_fold_stack] >>
  `LENGTH inst.inst_outputs <= 1` by metis_tac[regular_named_output_bound] >>
  drule_all materialised_emit_resources >> strip_tac >>
  `!out. inst.inst_outputs = [out] ==>
    stack_get_depth (Var out) emitted.ps_stack = SOME 0` by
    (rpt strip_tac >> irule materialised_emit_singleton_depth >> metis_tac[]) >>
  `arranged.ps_alloc.sa_spill_base = ps'.ps_alloc.sa_spill_base /\
   arranged.ps_alloc.sa_next_offset <= ps'.ps_alloc.sa_next_offset` by
    (drule_all regular_postfix_alloc_frame >>
     simp[emit_output_fold_alloc]) >>
  `EVERY (\(off,len). len = 0 \/ off + len <= arranged.ps_alloc.sa_spill_base \/
      arranged.ps_alloc.sa_next_offset <= off \/
      arranged.ps_alloc.sa_next_offset <= arranged.ps_alloc.sa_spill_base) (source_memory_read_ranges inst vs) /\
   inst_memory_safe arranged.ps_alloc inst vs vs'` by
    (irule regular_emit_memory_transport >> qexists `ps'` >> simp[]) >>
  `~is_pre_codegen_opcode inst.inst_opcode` by
    (`!bbs. EVERY (\bb. EVERY codegen_ready_inst bb.bb_instructions) bbs ==>
        EVERY codegen_ready_inst (fn_insts_blocks bbs)` by
       (Induct >> simp[fn_insts_blocks_def]) >>
     `codegen_ready_inst inst` by
       (qpat_x_assum `codegen_ready_fn fn` mp_tac >>
        qpat_x_assum `MEM inst (fn_insts fn)` mp_tac >>
        qpat_x_assum `!bbs. _ ==> EVERY codegen_ready_inst _` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        simp[codegen_ready_fn_def, fn_insts_def, EVERY_MEM] >>
        metis_tac[]) >>
     qpat_x_assum `codegen_ready_inst inst` mp_tac >>
     simp[codegen_ready_inst_def]) >>
  `plan_slots_bounded spill_base arranged` by
    fs[plan_state_residual_wf_def, residual_budget_wf_def] >>
  `EVERY (\op. op <> dead_stack_marker) (compute_operands inst)` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  suspend "emit_ready"
QED

Resume regular_inst_ok_sim[emit_ready]:
  drule_all regular_emit_ok_sim >>
  disch_then (qspec_then `o2pc` (qx_choose_then `after_emit` strip_assume_tac)) >>
  `venom_asm_rel lo emitted vs' after_emit` by metis_tac[] >>
  `asm_block_at prog mid.as_pc (execute_plan initial_fmp ([SOEmit name] ++ popops ++ optops))` by
    metis_tac[] >>
  `asm_block_at prog mid.as_pc [AsmOp name] /\
   asm_block_at prog after_emit.as_pc (execute_plan initial_fmp (popops ++ optops))` by
    (qpat_x_assum `asm_block_at prog mid.as_pc _` mp_tac >>
     qpat_x_assum `after_emit.as_pc = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     pure_rewrite_tac[execute_plan_append, execute_plan_def, exec_stack_op_def,
       MAP, FLAT, APPEND, asm_block_at_append, asm_block_at_cons] >>
     rpt strip_tac >> asm_rewrite_tac[asm_block_at_nil] >> decide_tac) >>
  suspend "emitted"
QED

Resume regular_inst_ok_sim[emitted]:
  `?spill_view. prefix_spill_wf initial_fmp lo (FRONT optops) spill_view` by
    (irule prefix_spill_wf_front_suffix >>
     qexistsl_tac [`iops ++ rops ++ [SOEmit name] ++ popops`, `ps`] >>
     qpat_x_assum `prefix_spill_wf initial_fmp _ _ _` mp_tac >>
     qpat_x_assum `ops = _` SUBST1_TAC >>
     POP_ASSUM_LIST (K all_tac) >> rewrite_tac[APPEND_ASSOC]) >>
  pop_assum strip_assume_tac >>
  `(if inst.inst_outputs = [] \/ is_halting then ([],emitted)
    else popmany_plan (MAP Var (FILTER (\out. ~MEM out next_liveness)
      inst.inst_outputs)) emitted) = (popops,popped)` by
    (`~(LENGTH inst.inst_outputs > 1)` by decide_tac >>
     qpat_x_assum `if inst.inst_outputs = [] \/ _ then (popops,popped) = _ else _` mp_tac >>
     qpat_x_assum `~(LENGTH inst.inst_outputs > 1)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> strip_tac >> IF_CASES_TAC >> gvs[]) >>
  `(if FILTER (\out. MEM out next_liveness) inst.inst_outputs = [] then ([],popped)
    else optimistic_swap_plan dfg inst next_liveness next_is_term popped) = (optops,tail)` by
    (qpat_x_assum `if inst.inst_outputs = [] \/ FILTER _ _ = [] then _ else _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     Cases_on `inst.inst_outputs = []` >> simp[] >> IF_CASES_TAC >> simp[]) >>
  drule_all regular_generated_postfix_sim_structural >>
  disch_then (qspec_then `o2pc` (qx_choose_then `endpoint` strip_assume_tac)) >>
  `asm_steps lo o2pc prog 1 mid = AsmOK after_emit` by
    (qpat_x_assum `asm_block_at prog mid.as_pc [AsmOp name]` mp_tac >>
     qpat_x_assum `asm_step_op o2pc name mid = AsmOK after_emit` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     once_rewrite_tac[arithmeticTheory.ONE] >>
     simp[asm_steps_def, asm_step_def, asm_block_at_def]) >>
  suspend "postfix_done"
QED

Resume regular_inst_ok_sim[postfix_done]:
  qexistsl_tac [`LENGTH (execute_plan initial_fmp (iops ++ rops)) +
    (1 + LENGTH (execute_plan initial_fmp (popops ++ optops)))`, `endpoint`] >>
  conj_tac
  >- (irule asm_steps_compose_ok >> qexists `mid` >> conj_tac
      >- asm_rewrite_tac[] >>
      irule asm_steps_compose_ok >> qexists `after_emit` >> asm_rewrite_tac[]) >>
  conj_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  qpat_x_assum `ops = _` SUBST1_TAC >>
  qpat_x_assum `endpoint.as_pc = _` mp_tac >>
  qpat_x_assum `after_emit.as_pc = _` mp_tac >>
  qpat_x_assum `mid.as_pc = _` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  pure_rewrite_tac[execute_plan_append, execute_plan_def, APPEND, LENGTH_APPEND, LENGTH] >>
  simp[exec_stack_op_def] >> decide_tac
QED

Finalise regular_inst_ok_sim

Theorem phi_popmany_singleton:
  !op ps d.
    stack_get_depth op ps.ps_stack = SOME d ==>
    popmany_plan [op] ps =
      let (sw, p) = do_swap d ps in
      (sw ++ [SOPop 1], p with ps_stack := stack_pop 1 p.ps_stack)
Proof
  rpt strip_tac >>
  simp[popmany_plan_def, is_contiguous_top_def,
       sortingTheory.QSORT_DEF, sortingTheory.PARTITION_DEF,
       sortingTheory.PART_DEF, popmany_individual_def] >>
  Cases_on `d = 1` >> simp[] >>
  Cases_on `d = 0` >> simp[do_swap_def]
QED

Theorem phi_swap_pop_sim[local]:
  !d ps sw p lo o2pc prog vs st.
    do_swap d ps = (sw,p) /\
    d < LENGTH ps.ps_stack /\
    spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
    ALL_DISTINCT ps.ps_stack /\
    DISJOINT (set ps.ps_stack) (FDOM ps.ps_spilled) /\
    prefix_spill_wf initial_fmp lo sw ps /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp (sw ++ [SOPop 1])) ==>
    ?st'. asm_steps lo o2pc prog
             (LENGTH (execute_plan initial_fmp (sw ++ [SOPop 1]))) st = AsmOK st' /\
          venom_asm_rel lo (p with ps_stack := stack_pop 1 p.ps_stack) vs st' /\
          st'.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp (sw ++ [SOPop 1]))
Proof
  rpt strip_tac >>
  gvs[execute_plan_append, asm_block_at_append] >>
  drule_all do_swap_venom_asm_rel_layout >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  `0 < LENGTH p.ps_stack` by
    (drule_all do_swap_stack_permutation >> simp[] >> strip_tac >>
     Cases_on `p.ps_stack` >> gvs[] >>
     Cases_on `ps.ps_stack` >> gvs[]) >>
  qspecl_then [`[SOPop 1]`, `initial_fmp`, `lo`, `o2pc`, `prog`, `p`, `vs`, `st'`]
    mp_tac simple_prefix_venom_asm_rel >>
  (impl_tac >-
    simp[is_simple_stack_op_def, prefix_wf_def, stack_op_wf_def]) >>
  simp[apply_simple_ops_def, apply_simple_op_def] >> strip_tac >>
  qexists `st''` >> simp[] >>
  simp[stack_pop_def] >>
  irule asm_steps_compose_ok >> qexists `st'` >> simp[]
QED

Theorem phi_popmany_singleton_sim[local]:
  !op ps d ops p lo o2pc prog vs st.
    stack_get_depth op ps.ps_stack = SOME d /\
    popmany_plan [op] ps = (ops,p) /\
    spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
    ALL_DISTINCT ps.ps_stack /\
    DISJOINT (set ps.ps_stack) (FDOM ps.ps_spilled) /\
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp ops) ==>
    ?st'. asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp ops)) st = AsmOK st' /\
          venom_asm_rel lo p vs st' /\
          st'.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp ops)
Proof
  rpt strip_tac >>
  drule phi_popmany_singleton >>
  simp[LET_THM] >> pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
  `d < LENGTH ps.ps_stack` by
    (drule stack_get_depth_bound >> simp[]) >>
  gvs[FRONT_APPEND_NOT_NIL] >>
  drule_all phi_swap_pop_sim >>
  disch_then (qspec_then `o2pc` mp_tac) >> simp[]
QED

Theorem phi_poke_fresh_distinct:
  !stk d op. ALL_DISTINCT stk /\ ~MEM op stk ==>
    ALL_DISTINCT (stack_poke d op stk)
Proof
  rpt strip_tac >>
  rw[EL_ALL_DISTINCT_EL_EQ, stack_poke_def, EL_LUPDATE] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  metis_tac[ALL_DISTINCT_EL_IMP, MEM_EL]
QED

Theorem phi_poke_fresh_disjoint:
  !stk d op s. DISJOINT (set stk) s /\ ~(op IN s) ==>
    DISJOINT (set (stack_poke d op stk)) s
Proof
  rw[pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION,
     stack_poke_def, MEM_EL, EL_LUPDATE] >>
  metis_tac[]
QED

Theorem phi_dup_rename_sim[local]:
  !d ps ds p lo o2pc prog vs st out v tail base.
    do_dup d ps = (ds,p) /\ d < LENGTH ps.ps_stack /\
    generated_plan_state_wf base ps /\
    operand_val vs lo (stack_peek d ps.ps_stack) = SOME v /\
    stack_peek d ps.ps_stack <> dead_stack_marker /\
    EVERY (\op. case op of Var x => x <> out | _ => T) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
      case op of Var x => x <> out | _ => T) /\
    prefix_spill_wf initial_fmp lo ds ps /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp (ds ++ tail)) ==>
    ?mid. asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp ds)) st = AsmOK mid /\
      venom_asm_rel lo (p with ps_stack := stack_poke 0 (Var out) p.ps_stack)
        (update_var out v vs) mid /\
      mid.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp ds) /\
      asm_block_at prog mid.as_pc (execute_plan initial_fmp tail)
Proof
  rpt strip_tac >>
  gvs[execute_plan_append, asm_block_at_append] >>
  `prefix_wf lo (LENGTH ps.ps_stack) ds` by
    (qspecl_then [`d`, `ps`, `lo`] mp_tac do_dup_wf_len >> simp[]) >>
  `EVERY is_prefix_op ds` by metis_tac[prefix_wf_every_prefix_op] >>
  drule_all mixed_prefix_venom_asm_rel >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  `spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
   ALL_DISTINCT ps.ps_stack /\
   DISJOINT (set ps.ps_stack) (FDOM ps.ps_spilled)` by
    fs[generated_plan_state_wf_def] >>
  `ALL_DISTINCT (top_n (d - 15) ps.ps_stack) /\
   DISJOINT (set (top_n (d - 15) ps.ps_stack)) (FDOM ps.ps_spilled)` by
    (conj_tac
     >- simp[top_n_def, ALL_DISTINCT_REVERSE, ALL_DISTINCT_TAKE] >>
     fs[pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >> gen_tac >>
     simp[top_n_def] >> metis_tac[MEM_TAKE, MEM_REVERSE]) >>
  qspecl_then [`d`, `ps`, `lo`] mp_tac do_dup_apply_relevant_align_layout >>
  simp[LET_THM] >> strip_tac >>
  `venom_asm_rel lo p vs st'` by
    (irule venom_asm_rel_ps_transfer >>
     qexists `apply_prefix_ops initial_fmp lo ds ps` >> gvs[] >>
     mp_tac (Q.SPECL [`d`, `ps`] do_dup_stack) >>
     asm_simp_tac std_ss []) >>
  `p.ps_stack = ps.ps_stack ++ [stack_peek d ps.ps_stack]` by
    (drule do_dup_stack_exact >> simp[]) >>
  `p.ps_spilled = ps.ps_spilled` by
    (qspecl_then [`d`, `ps`] mp_tac do_dup_layout_wf >> simp[]) >>
  irule venom_asm_rel_poke_update_var >>
  simp[stack_peek_def, EVERY_APPEND, EL_APPEND_EQN] >>
  `MEM (stack_peek d ps.ps_stack) ps.ps_stack` by
    (simp[stack_peek_def, MEM_EL] >>
     qexists `LENGTH ps.ps_stack - 1 - d` >> simp[]) >>
  gvs[EVERY_MEM, stack_peek_def] >> metis_tac[]
QED

Theorem phi_popmany_singleton_wf_cross_view[local]:
  !op p d ops q consumer lo.
    stack_get_depth op p.ps_stack = SOME d /\
    popmany_plan [op] p = (ops,q) /\
    spill_alloc_layout_wf p.ps_alloc p.ps_spilled /\
    ALL_DISTINCT p.ps_stack /\
    prefix_spill_wf initial_fmp lo (FRONT ops) consumer ==>
    prefix_spill_wf initial_fmp lo (FRONT ops) p
Proof
  rpt strip_tac >>
  drule phi_popmany_singleton >> simp[LET_THM] >>
  pairarg_tac >> gvs[] >> strip_tac >> gvs[FRONT_APPEND_NOT_NIL] >>
  `d < LENGTH p.ps_stack` by
    (drule stack_get_depth_bound >> simp[]) >>
  `prefix_spill_wf initial_fmp lo (FRONT sw) consumer` by
    (Cases_on `sw = []` >- simp[prefix_spill_wf_def] >>
     qpat_x_assum `prefix_spill_wf _ _ sw _` mp_tac >>
     `sw = FRONT sw ++ [LAST sw]` by metis_tac[SNOC_LAST_FRONT, SNOC_APPEND] >>
     metis_tac[prefix_spill_wf_prefix]) >>
  irule do_swap_prefix_spill_wf_from_front_cross_view >>
  conj_tac
  >- (qexistsl [`d`, `p'`] >>
      simp[top_n_def, ALL_DISTINCT_REVERSE, ALL_DISTINCT_TAKE]) >>
  simp[] >> qexists `consumer` >> simp[]
QED

Theorem phi_poke_cleanup_handoff[local]:
  !base ps out d lo ops q k.
    generated_plan_state_wf base ps /\
    ~MEM (Var out) ps.ps_stack /\ ~(Var out IN FDOM ps.ps_spilled) /\
    ops <> [] /\
    popmany_plan [Var out]
      (ps with ps_stack := stack_poke d (Var out) ps.ps_stack) = (ops,q) /\
    stack_get_depth (Var out) (stack_poke d (Var out) ps.ps_stack) = SOME k /\
    prefix_spill_wf initial_fmp lo (FRONT (SOPoke d (Var out) :: ops)) ps ==>
    let p = ps with ps_stack := stack_poke d (Var out) ps.ps_stack in
    spill_alloc_layout_wf p.ps_alloc p.ps_spilled /\
    ALL_DISTINCT p.ps_stack /\
    DISJOINT (set p.ps_stack) (FDOM p.ps_spilled) /\
    prefix_spill_wf initial_fmp lo (FRONT ops) p
Proof
  rpt strip_tac >> simp[LET_THM] >>
  `ALL_DISTINCT (stack_poke d (Var out) ps.ps_stack) /\
   DISJOINT (set (stack_poke d (Var out) ps.ps_stack)) (FDOM ps.ps_spilled)` by
    (fs[generated_plan_state_wf_def] >>
     metis_tac[phi_poke_fresh_distinct, phi_poke_fresh_disjoint]) >>
  `prefix_spill_wf initial_fmp lo (FRONT ops) ps` by
    (Cases_on `ops` >>
     gvs[FRONT_DEF, prefix_spill_wf_def, apply_prefix_op_def,
         apply_simple_op_def]) >>
  simp[] >> conj_tac >- fs[generated_plan_state_wf_def] >>
  irule phi_popmany_singleton_wf_cross_view >>
  simp[] >> conj_tac
  >- (qexistsl [`k`, `Var out`, `q`] >> simp[]) >>
  conj_tac >- fs[generated_plan_state_wf_def] >>
  qexists `ps` >> simp[]
QED

Theorem venom_asm_rel_push_lit_as_fresh_var:
  !lo ps vs as out value.
    venom_asm_rel lo
      (ps with ps_stack := SNOC (Lit value) ps.ps_stack) vs as /\
    ~MEM (Var out) ps.ps_stack /\
    Var out NOTIN FDOM ps.ps_spilled ==>
    venom_asm_rel lo
      (ps with ps_stack := SNOC (Var out) ps.ps_stack)
      (update_var out value vs) as
Proof
  rpt strip_tac >>
  gvs[venom_asm_rel_def, update_var_def] >>
  conj_tac
  >- (`plan_stack_rel lo (update_var out value vs)
          (SNOC (Lit value) ps.ps_stack) as.as_stack` by
        (irule plan_stack_rel_update_var >>
         simp[EVERY_MEM] >> rpt strip_tac >>
         Cases_on `op` >> gvs[] >> metis_tac[]) >>
      qpat_x_assum `plan_stack_rel lo (update_var out value vs)
          (SNOC (Lit value) ps.ps_stack) as.as_stack` mp_tac >>
      simp[update_var_def, plan_stack_rel_def, LENGTH_SNOC] >> strip_tac >>
      rw[plan_stack_rel_def, LENGTH_SNOC] >>
      first_x_assum (qspec_then `i` mp_tac) >>
      Cases_on `i` >>
      simp[REVERSE_SNOC, operand_val_def, lookup_var_def,
           dead_stack_marker_def, finite_mapTheory.FLOOKUP_UPDATE])
  >- (`plan_spill_rel lo (update_var out value vs)
          ps.ps_spilled as.as_memory` by
        (irule plan_spill_rel_update_var >>
         simp[] >> rpt strip_tac >> Cases_on `op` >> gvs[] >>
         metis_tac[]) >>
      gvs[update_var_def])
QED

(* Consumer-shaped simulation boundary for optimistic_swap_plan. *)
Theorem optimistic_swap_plan_postfix_sim[local]:
  !base dfg inst next_liveness next_is_term ps ops ps'
   initial_fmp lo o2pc prog vs st.
    generated_plan_state_wf base ps /\
    optimistic_swap_plan dfg inst next_liveness next_is_term ps = (ops,ps') /\
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp ops) ==>
    ?st'.
      asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp ops)) st = AsmOK st' /\
      venom_asm_rel lo ps' vs st' /\
      st'.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp ops) /\
      generated_plan_state_wf base ps'
Proof
  rpt strip_tac >>
  qpat_x_assum `optimistic_swap_plan _ _ _ _ _ = _` mp_tac >>
  simp[optimistic_swap_plan_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  TRY (strip_tac >> gvs[] >> qexists `st` >>
       simp[execute_plan_def, asm_steps_def] >> NO_TAC) >>
  CASE_TAC >> simp[] >> strip_tac >> gvs[]
  >- (qexists `st` >> simp[execute_plan_def, asm_steps_def]) >>
  `x < LENGTH ps.ps_stack` by metis_tac[stack_get_depth_bound] >>
  `ALL_DISTINCT (top_n (x + 1) ps.ps_stack)` by
    (simp[top_n_def] >> irule ALL_DISTINCT_TAKE >>
     simp[ALL_DISTINCT_REVERSE] >>
     fs[generated_plan_state_wf_def]) >>
  `prefix_spill_wf initial_fmp lo ops ps` by
    (irule doSwapSimTheory.do_swap_prefix_spill_wf_from_front_no_disjoint >>
     ASM_REWRITE_TAC[] >>
     (conj_tac >- (qexistsl [`x`, `ps'`] >> simp[])) >>
     fs[generated_plan_state_wf_def]) >>
  `generated_plan_state_wf base' ps'` by
    (qspecl_then [`base'`, `x`, `ps`, `lo`] mp_tac
       do_swap_generated_plan_state_wf >>
     ASM_REWRITE_TAC[]) >>
  qspecl_then [`x`, `ps`, `ops`, `ps'`, `lo`, `o2pc`, `prog`, `vs`, `st`]
    mp_tac doSwapSimTheory.do_swap_venom_asm_rel_layout >>
  impl_tac
  >- (fs[generated_plan_state_wf_def] >> ASM_REWRITE_TAC[]) >>
  strip_tac >> qexists_tac `st'` >> ASM_REWRITE_TAC[] >> decide_tac
QED

Theorem optimistic_swap_plan_postfix_sim_cross_view[local]:
  !base dfg inst next_liveness next_is_term ps ops ps'
   initial_fmp lo o2pc prog vs st spill_view.
    generated_plan_state_wf base ps /\
    optimistic_swap_plan dfg inst next_liveness next_is_term ps = (ops,ps') /\
    prefix_spill_wf initial_fmp lo (FRONT ops) spill_view /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp ops) ==>
    ?st'.
      asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp ops)) st = AsmOK st' /\
      venom_asm_rel lo ps' vs st' /\
      st'.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp ops) /\
      generated_plan_state_wf base ps'
Proof
  rpt gen_tac >> simp[generated_plan_state_wf_def] >> strip_tac >>
  drule_all optimistic_swap_plan_postfix_sim_structural >> simp[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >>
  fs[generated_plan_state_wf_def] >>
  metis_tac[doSwapSimTheory.do_swap_initial_fmp_front_transport]
QED
*)
Theorem generated_do_swap_initial_fmp_front_transport[local]:
  !base dist source target ops target' initial_fmp lo bound.
    generated_plan_state_wf base target /\
    do_swap dist target = (ops,target') /\
    dist < LENGTH target.ps_stack /\
    prefix_spill_wf initial_fmp lo (FRONT (SOInitialFmp bound :: ops)) source ==>
    prefix_spill_wf initial_fmp lo ops target
Proof
  rpt gen_tac >> simp[generated_plan_state_wf_def] >> strip_tac >>
  drule_all doSwapSimTheory.do_swap_initial_fmp_front_transport >> simp[]
QED

Theorem initial_fmp_dead_popmany:
  !out ps.
    popmany_plan [Var out]
      (ps with ps_stack := SNOC (Var out) ps.ps_stack) =
    ([SOPop 1], ps)
Proof
  rpt gen_tac >>
  `stack_get_depth (Var out) (SNOC (Var out) ps.ps_stack) = SOME 0` by
    simp[GSYM stack_push_def, stack_get_depth_push] >>
  simp[popmany_plan_def, is_contiguous_top_def,
       sortingTheory.QSORT_DEF, sortingTheory.PARTITION_DEF,
       sortingTheory.PART_DEF, popmany_individual_def, stack_pop_def,
       FOLDL, LENGTH_SNOC] >>
  Cases_on `ps` >> simp[SNOC_APPEND, TAKE_APPEND1,
                        plan_state_component_equality]
QED

Theorem assign_output_transfer[local]:
  !spill_base ps op nl iops ps1 dfg rops ps4 lo vs st out v.
    generated_plan_state_wf spill_base ps /\
    emit_input_plan ASSIGN [op] nl ps = (iops, ps1) /\
    1 <= LENGTH ps1.ps_stack /\
    reorder_plan dfg [op] ps1 = (rops, ps4) /\
    (?d. stack_get_depth op ps1.ps_stack = SOME d) /\
    ~MEM (Var out) ps.ps_stack /\ Var out NOTIN FDOM ps.ps_spilled /\
    op <> dead_stack_marker /\ operand_val vs lo op = SOME v /\
    venom_asm_rel lo ps4 vs st ==>
    generated_plan_state_wf spill_base
      (ps4 with ps_stack := stack_push (Var out) (stack_pop 1 ps4.ps_stack)) /\
    venom_asm_rel lo
      (ps4 with ps_stack := stack_push (Var out) (stack_pop 1 ps4.ps_stack))
      (update_var out v vs) st
Proof
  rpt gen_tac >> strip_tac >>
  `~MEM (Var out) ps1.ps_stack /\ Var out NOTIN FDOM ps1.ps_spilled` by
    (drule_all emit_input_plan_preserves_not_mem >> simp[]) >>
  `1 <= LENGTH ps4.ps_stack /\ ~MEM (Var out) ps4.ps_stack /\
   Var out NOTIN FDOM ps4.ps_spilled` by
    (drule (SIMP_RULE (srw_ss()) []
       (Q.SPECL [`dfg`, `[op]`] reorder_plan_preserves_not_mem_reachable)) >>
     disch_then drule_all >> simp[]) >>
  `stack_peek 0 ps4.ps_stack = op` by
    (drule_at (Pat `reorder_plan _ _ _ = _`) reorder_single_op_at_tos >>
     impl_tac >- metis_tac[] >>
     strip_tac >>
     qspec_then `ps4.ps_stack` mp_tac LAST_EL >>
     simp[stack_peek_def, arithmeticTheory.PRE_SUB1]) >>
  conj_tac
  >- (`generated_plan_state_wf spill_base
        (ps4 with ps_stack := stack_pop 1 ps4.ps_stack)` by
        (drule assign_preparation_postpop_wf >>
         disch_then drule >> disch_then drule >> disch_then drule >>
         simp[] >> metis_tac[]) >>
      drule generated_plan_state_wf_push >>
      disch_then (qspec_then `Var out` mp_tac) >>
      simp[stack_pop_def] >> metis_tac[rich_listTheory.MEM_TAKE]) >>
  `stack_push (Var out) (stack_pop 1 ps4.ps_stack) =
   stack_poke 0 (Var out) ps4.ps_stack` by
    (Cases_on `ps4.ps_stack` using SNOC_CASES >>
     gvs[stack_push_def, stack_pop_def, stack_poke_def, LUPDATE_SNOC,
         SNOC_APPEND, TAKE_APPEND]) >>
  simp[] >> irule venom_asm_rel_poke_update_var >>
  simp[] >> conj_tac
  >- (Cases >> simp[] >> metis_tac[]) >>
  simp[EVERY_MEM] >> Cases >> simp[] >> metis_tac[]
QED

Theorem assign_preparation_sim[local]:
  !spill_base ps op nl iops ps1 dfg rops ps4 lo o2pc prog vs st out v.
    generated_plan_state_wf spill_base ps /\
    emit_input_plan ASSIGN [op] nl ps = (iops, ps1) /\
    1 <= LENGTH ps1.ps_stack /\
    reorder_plan dfg [op] ps1 = (rops, ps4) /\
    (is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. op = Label l ==> IS_SOME (FLOOKUP lo l)) /\
    (!off. MEM (SORestore off) iops ==> off < dimword(:256)) /\
    ~MEM (Var out) ps.ps_stack /\ Var out NOTIN FDOM ps.ps_spilled /\
    op <> dead_stack_marker /\
    (!at. operand_equiv dfg op at ==> at <> dead_stack_marker) /\
    (!at. (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ at = op) /\
       operand_equiv dfg op at ==>
       operand_val vs lo op = operand_val vs lo at) /\
    operand_val vs lo op = SOME v /\ venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp (iops ++ rops)) ==>
    ?st4.
      asm_steps lo o2pc prog
        (LENGTH (execute_plan initial_fmp (iops ++ rops))) st = AsmOK st4 /\
      venom_asm_rel lo
        (ps4 with ps_stack := stack_push (Var out) (stack_pop 1 ps4.ps_stack))
        (update_var out v vs) st4 /\
      generated_plan_state_wf spill_base
        (ps4 with ps_stack := stack_push (Var out) (stack_pop 1 ps4.ps_stack)) /\
      st4.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp (iops ++ rops))
Proof
  rpt gen_tac >> strip_tac >>
  `?d. stack_get_depth op ps1.ps_stack = SOME d /\ d <= 16` by
    (drule_all assign_input_shallow >> simp[]) >>
  qpat_x_assum `asm_block_at _ _ _` mp_tac >>
  rewrite_tac[execute_plan_append, asm_block_at_append] >> strip_tac >>
  drule_all assign_input_sim >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  `asm_block_at prog st1.as_pc (execute_plan initial_fmp rops)` by
    (qpat_x_assum `st1.as_pc = _` (fn th => rewrite_tac[th]) >>
     first_assum ACCEPT_TAC) >>
  `!at. (MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled) /\
    operand_equiv dfg op at ==>
    operand_val vs lo op = operand_val vs lo at` by
    (drule_at (Pat `emit_input_plan _ _ _ _ = _`)
       emit_input_plan_inventory_subset >> simp[] >> metis_tac[]) >>
  drule emit_single_input_not_spilled >> disch_tac >>
  drule_all assign_singleton_reorder_sim >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  rename1 `venom_asm_rel lo ps4 vs st4` >>
  `generated_plan_state_wf spill_base
      (ps4 with ps_stack := stack_push (Var out) (stack_pop 1 ps4.ps_stack)) /\
   venom_asm_rel lo
      (ps4 with ps_stack := stack_push (Var out) (stack_pop 1 ps4.ps_stack))
      (update_var out v vs) st4` by
    (drule assign_output_transfer >>
     disch_then drule >> disch_then drule >> disch_then drule >>
     simp[] >> disch_then drule_all >> simp[]) >>
  qexists_tac `st4` >> simp[] >>
  drule_all asm_steps_compose_ok >> simp[]
QED

Theorem assign_postfix_sim[local]:
  !spill_base ps6 stk out nl halting dfg inst term pops ps8 opts ps9
   pre source lo o2pc prog vs st.
    generated_plan_state_wf spill_base ps6 /\
    ps6.ps_stack = stack_push (Var out) stk /\
    (if halting then ([], ps6)
     else popmany_plan (if MEM out nl then [] else [Var out]) ps6) =
      (pops, ps8) /\
    (if MEM out nl then optimistic_swap_plan dfg inst nl term ps8
     else ([], ps8)) = (opts, ps9) /\
    prefix_spill_wf initial_fmp lo (FRONT (pre ++ pops ++ opts)) source /\
    venom_asm_rel lo ps6 vs st /\
    asm_block_at prog st.as_pc (execute_plan initial_fmp (pops ++ opts)) ==>
    ?st9.
      asm_steps lo o2pc prog
        (LENGTH (execute_plan initial_fmp (pops ++ opts))) st = AsmOK st9 /\
      venom_asm_rel lo (release_dead_spills nl ps9) vs st9 /\
      st9.as_pc = st.as_pc + LENGTH (execute_plan initial_fmp (pops ++ opts))
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `MEM out nl`
  >- (`pops = [] /\ ps8 = ps6` by
        (Cases_on `halting` >> gvs[popmany_plan_def]) >>
      gvs[] >>
      `prefix_spill_wf initial_fmp lo (FRONT opts)
        (apply_prefix_ops initial_fmp lo pre source)` by
        (Cases_on `opts = []` >- simp[prefix_spill_wf_def] >>
         qpat_x_assum `prefix_spill_wf _ _ _ _` mp_tac >>
         simp[FRONT_APPEND_NOT_NIL, bump_prefix_spill_wf_append]) >>
      drule_all optimistic_swap_plan_postfix_sim_cross_view >>
      disch_then (qspec_then `o2pc` strip_assume_tac) >>
      qexists_tac `st'` >> simp[] >>
      irule venom_asm_rel_release_dead_spills >> simp[]) >>
  gvs[] >> Cases_on `halting`
  >- (gvs[] >> qexists_tac `st` >>
      simp[execute_plan_def, asm_steps_def] >>
      irule venom_asm_rel_release_dead_spills >> simp[]) >>
  `popmany_plan [Var out] ps6 =
     ([SOPop 1], ps6 with ps_stack := stk)` by
    (qspec_then `out` (qspec_then `ps6 with ps_stack := stk` mp_tac)
       initial_fmp_dead_popmany >>
     `ps6 with ps_stack := SNOC (Var out) stk = ps6` by
       simp[plan_state_component_equality, stack_push_def] >>
     simp[]) >>
  gvs[] >> once_rewrite_tac[ADD_COMM] >>
  irule initial_fmp_generated_postfix_sim >>
  simp[is_prefix_op_def] >>
  qexistsl_tac [`nl`, `ps6`] >> simp[] >>
  simp[prefix_wf_def, stack_op_wf_def, prefix_spill_wf_def,
       spill_op_wf_def, is_prefix_op_def, apply_prefix_ops_def,
       apply_prefix_op_def, apply_simple_op_def, stack_push_def,
       stack_pop_def, SNOC_APPEND, TAKE_APPEND]
QED

Theorem assign_inst_ok_sim:
  !fuel ctx lo o2pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label base ps vs as ops ps'.
    inst.inst_opcode = ASSIGN /\
    inst.inst_opcode <> INVOKE /\
    (* GAS readings are opaque at this level: venom_asm_rel deliberately does
       not relate them to Venom's GAS value.  The frame-aware invariant owns
       GAS, as it owns INVOKE. *)
    inst.inst_opcode <> GAS /\
    (* Source memory reads avoid the compiler-owned spill interval, mirroring
       source_memory_writes_disjoint and the context-level
       source_memory_reads_disjoint; memory_rel says nothing inside it. *)
    EVERY (\(off,len). len = 0 \/ off + len <= ps'.ps_alloc.sa_spill_base \/
                       ps'.ps_alloc.sa_next_offset <= off \/
                       ps'.ps_alloc.sa_next_offset <= ps'.ps_alloc.sa_spill_base)
      (source_memory_read_ranges inst vs) /\
    generated_plan_state_wf base ps /\
    codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\
    (* Jumps are simulated against the frame invariant (genFrameSim), whose
       statements carry the join-reorder and target-resolution premises a
       jump needs and land at the target block's pc. DJMP resolves the
       selector as a code address and checks the label against its targets. *)
    ~MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    (* EVM compatibility: DUP depth limit. Dischargeable from evm_compatible
       (LOG tc <= 4, INVOKE args bounded by fn arity). Pipeline obligation. *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth after input emission >= operand count.
       Dischargeable from plan_state invariant (stack tracks emitted inputs). *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Every variable input must be owned by the planner: each is either
       shallow enough to duplicate or available from the spill map.
       generated_plan_state_wf is structural and does not imply ownership. *)
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (* Label resolution: all label operands in label_offsets.
       Pipeline obligation from compute_label_offsets over full program. *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
    (* Cross-layer operand evaluation agreement.  In particular, Label
       operands must agree between vs_labels and generated label offsets. *)
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs lo op) /\
    (* DFG alias soundness: planner-equivalent operands denote the same
       runtime word under the current value state and label environment.
       This is an explicit pipeline obligation for alias-only reorder steps. *)
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val vs lo op = operand_val vs lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    (* SSA freshness: output variables not yet in plan state.
       Dischargeable from ssa_form + plan_state invariant
       (plan tracks defined vars, SSA ensures no redefinition). *)
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T)
                inst.inst_outputs) /\
    (* PHI soundness: stack-found phi var evaluates to resolved phi value.
       Dischargeable from block entry invariant: predecessor placed the
       resolved PHI value at the expected stack position. *)
    (!dist prev val_op.
       inst.inst_opcode = PHI /\
       stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
         ps.ps_stack = SOME dist /\
       vs.vs_prev_bb = SOME prev /\
       resolve_phi prev inst.inst_operands = SOME val_op ==>
       operand_val vs lo (stack_peek dist ps.ps_stack) =
         eval_operand val_op vs) /\
    (* A spill offset is pushed as a constant, so it fits in a word
       (codegen_assembly's assembly_target_safe gives this).  The
       prefix_spill_wf premise covers FRONT ops only, so it says nothing
       about a plan that ends in a restore, as an ASSIGN of a spilled
       variable's plan does. *)
    (!off. MEM (SORestore off) ops ==> off < dimword (:256)) /\
    (* Spill well-formedness for prefix ops.
       Dischargeable: provable from generate_inst_plan output
       (plan generator produces spill-well-formed prefixes). *)
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs as /\
    n2w initial_fmp = vs.vs_initial_fmp /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' /\
          inst_memory_safe ps'.ps_alloc inst vs vs' ==>
      ?n as'.
        asm_steps lo o2pc prog n as = AsmOK as' /\
        venom_asm_rel lo ps' vs' as' /\
        (~is_terminator inst.inst_opcode ==>
         as'.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp ops))
Proof
  rpt gen_tac >> strip_tac >> qx_gen_tac `vs'` >> strip_tac >>
  drule_all step_inst_assign_ok >> strip_tac >>
  Cases_on `emit_input_plan ASSIGN [op] next_liveness ps` >>
  rename1 `emit_input_plan ASSIGN [op] next_liveness ps = (iops, ps1)` >>
  Cases_on `reorder_plan dfg [op] ps1` >>
  rename1 `reorder_plan dfg [op] ps1 = (rops, ps4)` >>
  drule_all assign_plan_decompose >>
  disch_then (qspecl_then
    [`liveness`, `cfg`, `fn`, `is_halting`, `next_is_term`, `bb_label`]
    strip_assume_tac) >>
  gvs[compute_operands_def, python_stack_operands_def] >>
  qmatch_asmsub_abbrev_tac `popmany_plan _ ps6` >>
  `asm_block_at prog as.as_pc (execute_plan initial_fmp (iops ++ rops)) /\
   asm_block_at prog
     (as.as_pc + LENGTH (execute_plan initial_fmp (iops ++ rops)))
     (execute_plan initial_fmp (pops ++ opts))` by
    (qpat_x_assum `asm_block_at _ _ _` mp_tac >>
     pure_rewrite_tac[execute_plan_append, asm_block_at_append, LENGTH_APPEND,
                      ADD_ASSOC] >>
     disch_then strip_assume_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `~MEM (Var out) ps.ps_stack` by
    (qpat_x_assum `EVERY _ ps.ps_stack` mp_tac >>
     rewrite_tac[EVERY_MEM] >>
     disch_then (qspec_then `Var out` mp_tac) >> simp[]) >>
  `Var out NOTIN FDOM ps.ps_spilled` by
    (qpat_x_assum `!op'. op' IN FDOM ps.ps_spilled ==> _`
       (qspec_then `Var out` mp_tac) >> simp[]) >>
  `operand_val vs lo op = SOME v` by (sym_tac >> first_assum ACCEPT_TAC) >>
  drule assign_preparation_sim >>
  disch_then drule >> disch_then drule >> disch_then drule >>
  simp[Once EQ_SYM_EQ] >>
  disch_then (qspec_then `initial_fmp` mp_tac) >>
  disch_then drule_all >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  rename1 `generated_plan_state_wf spill_base ps` >>
  `generated_plan_state_wf spill_base ps6 /\
   venom_asm_rel lo ps6 (update_var out v vs) st4 /\
   ps6.ps_stack = stack_push (Var out) (stack_pop 1 ps4.ps_stack)` by
    simp[Abbr `ps6`] >>
  `asm_block_at prog st4.as_pc (execute_plan initial_fmp (pops ++ opts))` by
    (qpat_x_assum `st4.as_pc = _` (fn th => rewrite_tac[th]) >>
     once_rewrite_tac[ADD_COMM] >> first_assum ACCEPT_TAC) >>
  `prefix_spill_wf initial_fmp lo (FRONT ((iops ++ rops) ++ pops ++ opts)) ps` by
    (pure_rewrite_tac[APPEND_ASSOC] >> first_assum ACCEPT_TAC) >>
  drule_all assign_postfix_sim >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  qexistsl [`LENGTH (execute_plan initial_fmp (iops ++ rops)) +
             LENGTH (execute_plan initial_fmp (pops ++ opts))`, `st9`] >>
  conj_tac >- (irule asm_steps_compose_ok >> goal_assum drule >> simp[]) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  pure_rewrite_tac[execute_plan_append, LENGTH_APPEND] >>
  qpat_x_assum `st9.as_pc = _` SUBST1_TAC >>
  qpat_x_assum `st4.as_pc = _` SUBST1_TAC >>
  pure_rewrite_tac[execute_plan_append, LENGTH_APPEND] >> decide_tac

QED

(* LOG case of gen_inst_ok_sim: LOGn reads the memory range and topics off the stack and appends the log entry. *)
(* Offset, size and topics evaluating means every LOG operand does. *)
Theorem log_operands_some[local]:
  !rest s off sz topics.
    eval_operand (EL 0 (REVERSE rest)) s = SOME off /\
    eval_operand (EL 1 (REVERSE rest)) s = SOME sz /\
    eval_operands (DROP 2 (REVERSE rest)) s = SOME topics /\
    2 <= LENGTH rest ==>
    IS_SOME (eval_operands rest s)
Proof
  rpt strip_tac >> simp[venomStateTheory.eval_operands_IS_SOME_EVERY] >>
  `EVERY (\op. IS_SOME (eval_operand op s)) (REVERSE rest)`
    suffices_by simp[rich_listTheory.EVERY_REVERSE] >>
  `2 <= LENGTH (REVERSE rest)` by simp[] >>
  Cases_on `REVERSE rest` >> gvs[] >>
  Cases_on `t` >> gvs[] >>
  `IS_SOME (eval_operands t' s)` by simp[] >>
  gvs[venomStateTheory.eval_operands_IS_SOME_EVERY]
QED

Theorem step_inst_log_ok:
  !fuel ctx inst vs vs'.
    inst.inst_opcode = LOG /\ step_inst fuel ctx inst vs = OK vs' ==>
    ?tc rest off sz topics.
      ~vs.vs_call_ctx.cc_static /\
      inst.inst_operands = Lit tc :: rest /\
      LENGTH rest = w2n tc + 2 /\
      eval_operand (EL 0 (REVERSE rest)) vs = SOME off /\
      eval_operand (EL 1 (REVERSE rest)) vs = SOME sz /\
      eval_operands (DROP 2 (REVERSE rest)) vs = SOME topics /\
      vs' = vs with vs_logs := vs.vs_logs ++
        [<| logger := w2w vs.vs_call_ctx.cc_address;
            topics := topics;
            data := TAKE (w2n sz) (DROP (w2n off) vs.vs_memory ++
                                     REPLICATE (w2n sz) 0w) |>]
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[Once step_inst_def] >>
  Cases_on `is_terminator LOG` >> simp[] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  qpat_x_assum `inst.inst_opcode = LOG`
    (fn th => PURE_REWRITE_TAC[th]) >>
  simp_tac (srw_ss()) [] >>
  simp[LET_THM, AllCaseEqs()] >>
  strip_tac >> gvs[]
  (* the static guard can't have been skipped by a failing operand *)
  >>~- ([`eval_operands (Lit _ :: _) _ = NONE`],
         `IS_SOME (eval_operands rest vs)` by
           (irule log_operands_some >> simp[] >> metis_tac[]) >>
         gvs[optionTheory.IS_SOME_EXISTS, venomStateTheory.eval_operands_def,
             eval_operand_def]) >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem log_inst_plan_decompose:
  !liveness dfg cfg fn inst nl halting term bb ps ops ps' tc rest.
    inst.inst_opcode = LOG /\ inst.inst_operands = Lit tc :: rest /\
    inst_wf inst /\
    generate_inst_plan liveness dfg cfg fn inst nl halting term bb ps =
      SOME (ops,ps') ==>
    ?input_ops ps1 reorder_ops ps4.
      inst.inst_outputs = [] /\
      emit_input_plan LOG rest nl ps = (input_ops,ps1) /\
      reorder_plan dfg rest ps1 = (reorder_ops,ps4) /\
      ops = input_ops ++ reorder_ops ++
        [SOEmit ("LOG" ++ num_to_dec_string (w2n tc))] /\
      ps' = release_dead_spills nl
        (ps4 with ps_stack := stack_pop (LENGTH rest) ps4.ps_stack)
Proof
  rpt gen_tac >> strip_tac >>
  `inst.inst_outputs = []` by
    (qpat_x_assum `inst_wf inst` mp_tac >>
     simp[inst_wf_def]) >>
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_inst_plan_def, is_pre_codegen_opcode_def,
       is_unlowered_fmp_opcode_def, is_unlowered_internal_call_opcode_def,
       is_raw_fmp_opcode_def, is_fmp_param_opcode_def, is_param_opcode_def] >>
  simp[generate_regular_inst_plan_def, compute_operands_def,
       is_commutative_def, LET_THM] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
  simp[generate_emit_ops_def, venom_to_evm_name_def, LET_THM] >>
  strip_tac >> gvs[]
QED

Theorem log_asm_event_data[local]:
  !alloc vm am off sz.
    memory_rel alloc vm am /\
    (sz = 0 \/ off + sz <= alloc.sa_spill_base \/
     alloc.sa_next_offset <= off \/
     alloc.sa_next_offset <= alloc.sa_spill_base) ==>
    TAKE sz (DROP off vm ++ REPLICATE sz (0w:byte)) =
    TAKE sz (DROP off (if sz = 0 then am
                      else asm_expand_memory (off + sz) am))
Proof
  rpt gen_tac >> strip_tac >> Cases_on `sz = 0` >> simp[] >>
  irule returndata_agree >> rpt strip_tac >>
  fs[memory_rel_def] >> first_x_assum irule >> decide_tac
QED

Theorem log_asm_rel:
  !lo ps vs st n off sz topics tail.
    venom_asm_rel lo ps vs st /\
    st.as_stack = off :: sz :: (topics ++ tail) /\
    LENGTH topics = n /\
    (w2n sz = 0 \/ w2n off + w2n sz <= ps.ps_alloc.sa_spill_base \/
     ps.ps_alloc.sa_next_offset <= w2n off \/
     ps.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_spill_base) /\
    ~vs.vs_call_ctx.cc_static ==>
    ?st'. asm_log n st = AsmOK st' /\
      venom_asm_rel lo
        (ps with ps_stack := stack_pop (n + 2) ps.ps_stack)
        (vs with vs_logs := vs.vs_logs ++
          [<| logger := w2w vs.vs_call_ctx.cc_address;
              topics := topics;
              data := TAKE (w2n sz) (DROP (w2n off) vs.vs_memory ++
                                       REPLICATE (w2n sz) 0w) |>]) st' /\
      st'.as_pc = st.as_pc + 1
Proof
  rpt gen_tac >> strip_tac >>
  `n + 2 <= LENGTH ps.ps_stack` by
    fs[venom_asm_rel_def, plan_stack_rel_def] >>
  `plan_stack_rel lo vs (stack_pop (n + 2) ps.ps_stack)
       (DROP (n + 2) st.as_stack)` by
    (pure_rewrite_tac[stack_pop_def] >> irule plan_stack_rel_pop >>
     fs[venom_asm_rel_def]) >>
  `memory_rel ps.ps_alloc vs.vs_memory st.as_memory` by
    fs[venom_asm_rel_def] >>
  `TAKE (w2n sz) (DROP (w2n off) vs.vs_memory ++ REPLICATE (w2n sz) 0w) =
   TAKE (w2n sz) (DROP (w2n off)
     (if w2n sz = 0 then st.as_memory
      else asm_expand_memory (w2n off + w2n sz) st.as_memory))` by
    (irule log_asm_event_data >> qexists_tac `ps.ps_alloc` >>
     asm_rewrite_tac[]) >>
  `plan_spill_rel lo vs ps.ps_spilled
     (if w2n sz = 0 then st.as_memory
      else asm_expand_memory (w2n off + w2n sz) st.as_memory)` by
    (Cases_on `sz = 0w` >> simp[] >>
     fs[venom_asm_rel_def] >> irule plan_spill_rel_expand >> simp[]) >>
  `memory_rel ps.ps_alloc vs.vs_memory
     (if w2n sz = 0 then st.as_memory
      else asm_expand_memory (w2n off + w2n sz) st.as_memory)` by
    (Cases_on `sz = 0w` >> simp[] >>
     irule strongPrefixSimTheory.memory_rel_expand >> simp[]) >>
  `!logs op. operand_val (vs with vs_logs := logs) lo op =
             operand_val vs lo op` by
    (gen_tac >> Cases >> simp[operand_val_def]) >>
  `~st.as_call_ctx.cc_static` by fs[venom_asm_rel_def] >>
  simp[asm_log_def, LET_THM, asm_next_def] >>
  gvs[venom_asm_rel_def, plan_stack_rel_def, plan_spill_rel_def,
      TAKE_APPEND1]
QED

Theorem log_opcode_dispatch:
  !n lo o2pc st.
    n <= 4 ==>
    asm_step lo o2pc (AsmOp ("LOG" ++ num_to_dec_string n)) st = asm_log n st
Proof
  rpt gen_tac >> strip_tac >>
  `n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4` by decide_tac >>
  gvs[] >>
  simp[asm_step_def, asm_step_op_def,
       asm_step_arith_def, asm_step_compare_def, asm_step_bitwise_def,
       asm_step_memory_def, asm_step_control_def, asm_step_extcall_def,
       asm_step_copy_def, asm_step_context_def,
       dup_table_def, swap_table_def, log_table_def] >>
  EVAL_TAC
QED

Theorem log_emit_step_rel:
  !lo o2pc prog ps vs st nl n off sz topics tail.
    venom_asm_rel lo ps vs st /\
    st.as_stack = off :: sz :: (topics ++ tail) /\
    LENGTH topics = n /\ n <= 4 /\
    (w2n sz = 0 \/ w2n off + w2n sz <= ps.ps_alloc.sa_spill_base \/
     ps.ps_alloc.sa_next_offset <= w2n off \/
     ps.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_spill_base) /\
    ~vs.vs_call_ctx.cc_static /\
    asm_block_at prog st.as_pc
      [AsmOp ("LOG" ++ num_to_dec_string n)] ==>
    ?st'. asm_steps lo o2pc prog 1 st = AsmOK st' /\
      venom_asm_rel lo
        (release_dead_spills nl
          (ps with ps_stack := stack_pop (n + 2) ps.ps_stack))
        (vs with vs_logs := vs.vs_logs ++
          [<| logger := w2w vs.vs_call_ctx.cc_address;
              topics := topics;
              data := TAKE (w2n sz) (DROP (w2n off) vs.vs_memory ++
                                       REPLICATE (w2n sz) 0w) |>]) st' /\
      st'.as_pc = st.as_pc + 1
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `?st'. asm_log n st = AsmOK st' /\
    venom_asm_rel lo
      (ps with ps_stack := stack_pop (n + 2) ps.ps_stack)
      (vs with vs_logs := vs.vs_logs ++
        [<| logger := w2w vs.vs_call_ctx.cc_address;
            topics := topics;
            data := TAKE (w2n sz) (DROP (w2n off) vs.vs_memory ++
                                     REPLICATE (w2n sz) 0w) |>]) st' /\
    st'.as_pc = st.as_pc + 1` by
    (irule log_asm_rel >> asm_rewrite_tac[] >>
     qexists_tac `tail` >> simp[]) >>
  qexists_tac `st'` >> simp[] >> conj_tac
  >- (fs[asm_block_at_def] >>
      `st.as_pc < LENGTH prog` by decide_tac >>
      drule asm_step_log >>
      disch_then (mp_tac o SPEC_ALL) >>
      simp[asm_step_one]) >>
  drule venom_asm_rel_release_dead_spills >>
  disch_then (qspec_then `nl` mp_tac) >> simp[]
QED

Theorem log_prefix_sim[local]:
  !base ps rest nl input_ops ps1 dfg reorder_ops ps4 lo o2pc prog vs st.
    generated_plan_state_wf base ps /\
    (!op. MEM op rest /\ is_var_operand op ==>
      MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled) /\
    (!l. MEM (Label l) rest ==> IS_SOME (FLOOKUP lo l)) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker) rest /\
    (!op at. MEM op rest /\
      (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at rest) /\
      operand_equiv dfg op at ==>
      operand_val vs lo op = operand_val vs lo at) /\
    emit_input_plan LOG rest nl ps = (input_ops,ps1) /\
    LENGTH rest <= LENGTH ps1.ps_stack /\ LENGTH rest <= 16 /\
    reorder_plan dfg rest ps1 = (reorder_ops,ps4) /\
    prefix_spill_wf initial_fmp lo (input_ops ++ reorder_ops) ps /\
    venom_asm_rel lo ps vs st /\
    asm_block_at prog st.as_pc
      (execute_plan initial_fmp (input_ops ++ reorder_ops)) ==>
    ?st'. asm_steps lo o2pc prog
      (LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops))) st =
      AsmOK st' /\ venom_asm_rel lo ps4 vs st' /\
      st'.as_pc = st.as_pc +
        LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops)) /\
      ps4.ps_stack = stack_pop (LENGTH rest) ps4.ps_stack ++ rest
Proof
  rpt gen_tac >> strip_tac >>
  `!off. MEM (SOSpill off) (input_ops ++ reorder_ops) \/
         MEM (SORestore off) (input_ops ++ reorder_ops) ==>
         off < dimword(:256)` by metis_tac[prefix_spill_wf_address_bound] >>
  `residual_budget_wf base' [] ps` by
    metis_tac[generated_plan_state_wf_residual_nil] >>
  `pending_inventory_wf rest ps1 /\
   (!x. LIST_ELEM_COUNT x rest <= LIST_ELEM_COUNT x ps1.ps_stack)` by
    metis_tac[emit_input_plan_pending_inventory, emit_input_plan_materialised] >>
  `asm_block_at prog st.as_pc (execute_plan initial_fmp input_ops) /\
   asm_block_at prog
     (st.as_pc + LENGTH (execute_plan initial_fmp input_ops))
     (execute_plan initial_fmp reorder_ops)` by
    fs[execute_plan_append, asm_block_at_append] >>
  `LOG <> INVOKE` by simp[] >>
  `!off. MEM (SOSpill off) input_ops \/ MEM (SORestore off) input_ops ==>
    off < dimword(:256)` by metis_tac[MEM_APPEND] >>
  drule_all emit_input_plan_venom_asm_rel_addresses >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  rename1 `venom_asm_rel lo ps1 vs st1` >> fs[] >>
  `!off. MEM (SOSpill off) reorder_ops \/ MEM (SORestore off) reorder_ops ==>
    off < dimword(:256)` by metis_tac[MEM_APPEND] >>
  `asm_block_at prog st1.as_pc (execute_plan initial_fmp reorder_ops)` by
    metis_tac[] >>
  `ps4.ps_stack = stack_pop (LENGTH rest) ps4.ps_stack ++ rest` by
    (irule reorder_plan_materialised_suffix >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  `!op at. MEM op rest /\
    (MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled) /\
    operand_equiv dfg op at ==>
    operand_val vs lo op = operand_val vs lo at` by
    (drule_at (Pat `emit_input_plan _ _ _ _ = _`)
       emit_input_plan_inventory_subset >> metis_tac[]) >>
  drule_all (SRULE [] reorder_plan_venom_asm_rel_residual_addresses) >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  goal_assum (drule_at Any) >>
  conj_tac
  >- (qpat_x_assum `ps4.ps_stack = _` kall_tac >>
      simp[execute_plan_append, LENGTH_APPEND, asm_steps_add]) >>
  conj_tac
  >- (qpat_x_assum `ps4.ps_stack = _` kall_tac >>
      simp[execute_plan_append, LENGTH_APPEND]) >>
  first_assum ACCEPT_TAC
QED

Theorem evaluated_suffix_stack[local]:
  !lo vs stk astk below rest vals.
    plan_stack_rel lo vs stk astk /\ stk = below ++ rest /\
    EVERY (\op. op <> dead_stack_marker) rest /\
    (!op. MEM op rest ==> eval_operand op vs = operand_val vs lo op) /\
    eval_operands (REVERSE rest) vs = SOME vals ==>
    ?tail. astk = vals ++ tail
Proof
  rpt gen_tac >> strip_tac >>
  drule eval_operands_indexed >> strip_tac >>
  `TAKE (LENGTH vals) astk = vals` by
    (irule LIST_EQ >>
     fs[plan_stack_rel_def, LENGTH_TAKE] >>
     rpt strip_tac >> simp[EL_TAKE] >>
     `MEM (EL x (REVERSE rest)) rest` by
       metis_tac[EL_MEM, MEM_REVERSE, LENGTH_REVERSE] >>
     `EL x (REVERSE rest) <> dead_stack_marker` by
       (qpat_x_assum `EVERY _ rest` mp_tac >>
        simp[EVERY_MEM] >> strip_tac >>
        CCONTR_TAC >> gvs[]) >>
     qpat_x_assum `!i. i < LENGTH rest ==> _`
       (qspec_then `x` mp_tac) >>
     qpat_x_assum `!i. i < LENGTH below + LENGTH rest ==> _`
       (qspec_then `x` mp_tac) >>
     simp[REVERSE_APPEND, EL_APPEND1] >>
     metis_tac[optionTheory.SOME_11]) >>
  qexists_tac `DROP (LENGTH vals) astk` >>
  metis_tac[TAKE_DROP]
QED

Theorem log_runtime_stack:
  !lo ps vs st rest dfg n off sz topics.
    venom_asm_rel lo ps vs st /\
    ps.ps_stack = stack_pop (LENGTH rest) ps.ps_stack ++ rest /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker) rest /\
    (!op. MEM op rest ==> eval_operand op vs = operand_val vs lo op) /\
    LENGTH rest = n + 2 /\
    eval_operand (EL 0 (REVERSE rest)) vs = SOME off /\
    eval_operand (EL 1 (REVERSE rest)) vs = SOME sz /\
    eval_operands (DROP 2 (REVERSE rest)) vs = SOME topics ==>
    (?tail. st.as_stack = off :: sz :: (topics ++ tail)) /\ LENGTH topics = n
Proof
  rpt gen_tac >> strip_tac >>
  `LENGTH (REVERSE rest) = n + 2` by simp[] >>
  `?a b xs. REVERSE rest = a :: b :: xs` by
    (Cases_on `REVERSE rest` >- fs[] >>
     rename1 `REVERSE rest = a :: ts` >>
     Cases_on `ts` >> fs[]) >>
  `eval_operands (REVERSE rest) vs = SOME (off :: sz :: topics)` by
    (qpat_x_assum `eval_operand (EL 0 _) _ = _` mp_tac >>
     qpat_x_assum `eval_operand (EL 1 _) _ = _` mp_tac >>
     qpat_x_assum `eval_operands (DROP 2 _) _ = _` mp_tac >>
     simp[eval_operands_def]) >>
  conj_tac
  >- (`?tail. st.as_stack = (off :: sz :: topics) ++ tail` by
        (irule evaluated_suffix_stack >>
         qexistsl_tac [`stack_pop (LENGTH rest) ps.ps_stack`, `lo`,
           `rest`, `ps.ps_stack`, `vs`] >>
         conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac
         >- (qpat_x_assum `EVERY _ rest` mp_tac >>
             simp[EVERY_MEM] >> metis_tac[]) >>
         qpat_x_assum `ps.ps_stack = _` kall_tac >>
         fs[venom_asm_rel_def]) >> fs[]) >>
  drule eval_operands_indexed >> simp[]
QED

Theorem log_read_disjoint_emit:
  !inst tc rest vs off sz topics ps' nl ps4.
    inst.inst_opcode = LOG /\ inst.inst_operands = Lit tc :: rest /\
    LENGTH rest = w2n tc + 2 /\
    eval_operand (EL 0 (REVERSE rest)) vs = SOME off /\
    eval_operand (EL 1 (REVERSE rest)) vs = SOME sz /\
    eval_operands (DROP 2 (REVERSE rest)) vs = SOME topics /\
    ps' = release_dead_spills nl
      (ps4 with ps_stack := stack_pop (LENGTH rest) ps4.ps_stack) /\
    EVERY (\(off,len). len = 0 \/ off + len <= ps'.ps_alloc.sa_spill_base \/
      ps'.ps_alloc.sa_next_offset <= off \/
      ps'.ps_alloc.sa_next_offset <= ps'.ps_alloc.sa_spill_base) (source_memory_read_ranges inst vs) ==>
    (w2n sz = 0 \/ w2n off + w2n sz <= ps4.ps_alloc.sa_spill_base \/
     ps4.ps_alloc.sa_next_offset <= w2n off \/
     ps4.ps_alloc.sa_next_offset <= ps4.ps_alloc.sa_spill_base)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `EVERY _ (source_memory_read_ranges _ _)` mp_tac >>
  qpat_x_assum `eval_operand (EL 0 _) _ = _` mp_tac >>
  simp[contextCodegenRelTheory.source_memory_read_ranges_def,
       contextCodegenRelTheory.memory_range_of_operands_def,
       release_dead_spills_spill_base, release_dead_spills_next_offset]
QED

Theorem log_input_ownership[local]:
  !xs ps.
    (!op. MEM op xs /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) ==>
    !op. MEM op xs /\ is_var_operand op ==>
      MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled
Proof
  rpt strip_tac >>
  qpat_x_assum `!op. MEM op xs /\ _ ==> _` (qspec_then `op` mp_tac) >>
  simp[] >> strip_tac
  >- (disj1_tac >> drule stack_get_depth_props >> strip_tac >>
      fs[stack_peek_def] >>
      qpat_x_assum `EL _ _ = op` (fn th => rewrite_tac[GSYM th]) >>
      irule EL_MEM >> decide_tac) >>
  disj2_tac >> Cases_on `op IN FDOM ps.ps_spilled` >>
  fs[finite_mapTheory.FLOOKUP_DEF]
QED

Theorem log_inst_ok_sim:
  !fuel ctx lo o2pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label base ps vs as ops ps'.
    inst.inst_opcode = LOG /\
    inst.inst_opcode <> INVOKE /\
    (* GAS readings are opaque at this level: venom_asm_rel deliberately does
       not relate them to Venom's GAS value.  The frame-aware invariant owns
       GAS, as it owns INVOKE. *)
    inst.inst_opcode <> GAS /\
    (* Source memory reads avoid the compiler-owned spill interval, mirroring
       source_memory_writes_disjoint and the context-level
       source_memory_reads_disjoint; memory_rel says nothing inside it. *)
    EVERY (\(off,len). len = 0 \/ off + len <= ps'.ps_alloc.sa_spill_base \/
                       ps'.ps_alloc.sa_next_offset <= off \/
                       ps'.ps_alloc.sa_next_offset <= ps'.ps_alloc.sa_spill_base)
      (source_memory_read_ranges inst vs) /\
    generated_plan_state_wf base ps /\
    codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\
    (* Jumps are simulated against the frame invariant (genFrameSim), whose
       statements carry the join-reorder and target-resolution premises a
       jump needs and land at the target block's pc. DJMP resolves the
       selector as a code address and checks the label against its targets. *)
    ~MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    (* The EVM has LOG0 to LOG4 only; inst_wf allows larger topic counts. *)
    (inst.inst_opcode = LOG ==>
     ?tc rest. inst.inst_operands = Lit tc :: rest /\ w2n tc <= 4) /\
    (* EVM compatibility: DUP depth limit. Dischargeable from evm_compatible
       (LOG tc <= 4, INVOKE args bounded by fn arity). Pipeline obligation. *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth after input emission >= operand count.
       Dischargeable from plan_state invariant (stack tracks emitted inputs). *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Every variable input must be owned by the planner: each is either
       shallow enough to duplicate or available from the spill map.
       generated_plan_state_wf is structural and does not imply ownership. *)
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (* Label resolution: all label operands in label_offsets.
       Pipeline obligation from compute_label_offsets over full program. *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
    (* Cross-layer operand evaluation agreement.  In particular, Label
       operands must agree between vs_labels and generated label offsets. *)
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs lo op) /\
    (* DFG alias soundness: planner-equivalent operands denote the same
       runtime word under the current value state and label environment.
       This is an explicit pipeline obligation for alias-only reorder steps. *)
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val vs lo op = operand_val vs lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    (* SSA freshness: output variables not yet in plan state.
       Dischargeable from ssa_form + plan_state invariant
       (plan tracks defined vars, SSA ensures no redefinition). *)
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T)
                inst.inst_outputs) /\
    (* PHI soundness: stack-found phi var evaluates to resolved phi value.
       Dischargeable from block entry invariant: predecessor placed the
       resolved PHI value at the expected stack position. *)
    (!dist prev val_op.
       inst.inst_opcode = PHI /\
       stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
         ps.ps_stack = SOME dist /\
       vs.vs_prev_bb = SOME prev /\
       resolve_phi prev inst.inst_operands = SOME val_op ==>
       operand_val vs lo (stack_peek dist ps.ps_stack) =
         eval_operand val_op vs) /\
    (* Spill well-formedness for prefix ops.
       Dischargeable: provable from generate_inst_plan output
       (plan generator produces spill-well-formed prefixes). *)
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs as /\
    n2w initial_fmp = vs.vs_initial_fmp /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' /\
          inst_memory_safe ps'.ps_alloc inst vs vs' ==>
      ?n as'.
        asm_steps lo o2pc prog n as = AsmOK as' /\
        venom_asm_rel lo ps' vs' as' /\
        (~is_terminator inst.inst_opcode ==>
         as'.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp ops))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  drule_all step_inst_log_ok >> strip_tac >>
  drule_all log_inst_plan_decompose >> strip_tac >>
  `compute_operands inst = rest` by simp[compute_operands_def] >>
  `!op. MEM op rest /\ is_var_operand op ==>
    MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled` by
    (drule log_input_ownership >> simp[]) >>
  `prefix_spill_wf initial_fmp lo (input_ops ++ reorder_ops) ps` by
    metis_tac[FRONT_APPEND, FRONT_DEF, APPEND_ASSOC, APPEND_NIL] >>
  `asm_block_at prog as.as_pc
     (execute_plan initial_fmp (input_ops ++ reorder_ops))` by
    (fs[execute_plan_append, asm_block_at_append]) >>
  `LENGTH rest <= LENGTH ps1.ps_stack /\ LENGTH rest <= 16` by
    (qpat_x_assum `LENGTH (compute_operands inst) <= LENGTH _`
       mp_tac >> simp[] >> strip_tac >>
     qpat_x_assum `LENGTH (compute_operands inst) <= 16` mp_tac >> simp[]) >>
  qpat_assum `compute_operands inst = rest`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  drule_all log_prefix_sim >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  rename1 `venom_asm_rel lo ps4 vs mid` >>
  drule_all log_runtime_stack >> strip_tac >>
  drule_all log_read_disjoint_emit >> disch_then assume_tac >>
  `w2n tc <= 4` by fs[] >>
  `asm_block_at prog mid.as_pc
     [AsmOp ("LOG" ++ num_to_dec_string (w2n tc))]` by
    (qpat_x_assum `ps4.ps_stack = _` kall_tac >>
     fs[execute_plan_append, execute_plan_def, exec_stack_op_def,
        asm_block_at_append]) >>
  drule_all log_emit_step_rel >>
  disch_then (qspecl_then [`o2pc`, `next_liveness`] strip_assume_tac) >>
  qpat_x_assum `ps4.ps_stack = _` kall_tac >>
  qexistsl_tac [`LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops)) + 1`, `st'`] >>
  conj_tac >- simp[asm_steps_add] >>
  conj_tac >- (qpat_x_assum `venom_asm_rel lo (release_dead_spills _ _) _ st'`
                 mp_tac >> simp[]) >>
  simp[execute_plan_append, execute_plan_def, exec_stack_op_def]
QED

(* ASSERT case of gen_inst_ok_sim, success path: ISZERO; PUSH revert; JUMPI falls through on a nonzero condition. *)
Theorem assert_inst_ok_sim:
  !fuel ctx lo o2pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label base ps vs as ops ps'.
    inst.inst_opcode = ASSERT /\
    inst.inst_opcode <> INVOKE /\
    (* GAS readings are opaque at this level: venom_asm_rel deliberately does
       not relate them to Venom's GAS value.  The frame-aware invariant owns
       GAS, as it owns INVOKE. *)
    inst.inst_opcode <> GAS /\
    (* Source memory reads avoid the compiler-owned spill interval, mirroring
       source_memory_writes_disjoint and the context-level
       source_memory_reads_disjoint; memory_rel says nothing inside it. *)
    EVERY (\(off,len). len = 0 \/ off + len <= ps'.ps_alloc.sa_spill_base \/
                       ps'.ps_alloc.sa_next_offset <= off \/
                       ps'.ps_alloc.sa_next_offset <= ps'.ps_alloc.sa_spill_base)
      (source_memory_read_ranges inst vs) /\
    generated_plan_state_wf base ps /\
    codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\
    (* Jumps are simulated against the frame invariant (genFrameSim), whose
       statements carry the join-reorder and target-resolution premises a
       jump needs and land at the target block's pc. DJMP resolves the
       selector as a code address and checks the label against its targets. *)
    ~MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    (* ASSERT's failure branch pushes the shared revert label. *)
    (inst.inst_opcode = ASSERT ==> IS_SOME (FLOOKUP lo "revert")) /\
    (* EVM compatibility: DUP depth limit. Dischargeable from evm_compatible
       (LOG tc <= 4, INVOKE args bounded by fn arity). Pipeline obligation. *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth after input emission >= operand count.
       Dischargeable from plan_state invariant (stack tracks emitted inputs). *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Every variable input must be owned by the planner: each is either
       shallow enough to duplicate or available from the spill map.
       generated_plan_state_wf is structural and does not imply ownership. *)
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (* Label resolution: all label operands in label_offsets.
       Pipeline obligation from compute_label_offsets over full program. *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
    (* Cross-layer operand evaluation agreement.  In particular, Label
       operands must agree between vs_labels and generated label offsets. *)
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs lo op) /\
    (* DFG alias soundness: planner-equivalent operands denote the same
       runtime word under the current value state and label environment.
       This is an explicit pipeline obligation for alias-only reorder steps. *)
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val vs lo op = operand_val vs lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    (* SSA freshness: output variables not yet in plan state.
       Dischargeable from ssa_form + plan_state invariant
       (plan tracks defined vars, SSA ensures no redefinition). *)
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T)
                inst.inst_outputs) /\
    (* PHI soundness: stack-found phi var evaluates to resolved phi value.
       Dischargeable from block entry invariant: predecessor placed the
       resolved PHI value at the expected stack position. *)
    (!dist prev val_op.
       inst.inst_opcode = PHI /\
       stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
         ps.ps_stack = SOME dist /\
       vs.vs_prev_bb = SOME prev /\
       resolve_phi prev inst.inst_operands = SOME val_op ==>
       operand_val vs lo (stack_peek dist ps.ps_stack) =
         eval_operand val_op vs) /\
    (* Spill well-formedness for prefix ops.
       Dischargeable: provable from generate_inst_plan output
       (plan generator produces spill-well-formed prefixes). *)
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs as /\
    n2w initial_fmp = vs.vs_initial_fmp /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' /\
          inst_memory_safe ps'.ps_alloc inst vs vs' ==>
      ?n as'.
        asm_steps lo o2pc prog n as = AsmOK as' /\
        venom_asm_rel lo ps' vs' as' /\
        (~is_terminator inst.inst_opcode ==>
         as'.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp ops))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  drule_at (Pat `step_inst _ _ _ _ = OK _`) step_inst_assert_ok >>
  simp[] >> strip_tac >>
  drule_all assert_plan_decompose >> strip_tac >>
  gvs[] >>
  `spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled` by
    fs[generated_plan_state_wf_def] >>
  `?st2 rest.
     asm_steps lo o2pc prog
       (LENGTH (execute_plan initial_fmp (inp ++ reo))) as = AsmOK st2 /\
     venom_asm_rel lo p2 vs st2 /\ st2.as_stack = v :: rest /\
     asm_block_at prog st2.as_pc
       (execute_plan initial_fmp
         [SOEmit "ISZERO"; SOPushLabel "revert"; SOEmit "JUMPI"]) /\
     st2.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp (inp ++ reo))` by
    (irule assert_prepare_full_rel >>
     goal_assum $ drule_at Any >> simp[] >>
     goal_assum $ drule_at Any >> simp[] >>
     goal_assum $ drule_at Any >> simp[] >>
     qexistsl_tac [`next_liveness`, `ASSERT`] >> simp[] >> metis_tac[]) >>
  `asm_block_at prog st2.as_pc
     [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"]` by
    fs[execute_plan_def, exec_stack_op_def] >>
  drule_all asm_assert_nonzero >>
  disch_then (qspecl_then [`o2pc`] assume_tac) >>
  qexistsl_tac [`LENGTH (execute_plan initial_fmp (inp ++ reo)) + 3`,
    `st2 with <|as_stack := rest; as_pc := st2.as_pc + 3|>`] >>
  conj_tac
  >- (irule asm_steps_compose_ok >> goal_assum $ drule_at Any >> simp[]) >>
  conj_tac
  >- (irule venom_asm_rel_release_dead_spills >>
      irule venom_asm_rel_consume_one >> goal_assum $ drule_at Any >> simp[]) >>
  simp[execute_plan_append, execute_plan_def, exec_stack_op_def] >> decide_tac
QED

(* ASSERT_UNREACHABLE case of gen_inst_ok_sim, success path: PUSH end; JUMPI jumps over INVALID to the fresh end label on a nonzero condition. *)
Theorem assert_unreachable_inst_ok_sim:
  !fuel ctx lo o2pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label base ps vs as ops ps'.
    inst.inst_opcode = ASSERT_UNREACHABLE /\
    inst.inst_opcode <> INVOKE /\
    (* GAS readings are opaque at this level: venom_asm_rel deliberately does
       not relate them to Venom's GAS value.  The frame-aware invariant owns
       GAS, as it owns INVOKE. *)
    inst.inst_opcode <> GAS /\
    (* Source memory reads avoid the compiler-owned spill interval, mirroring
       source_memory_writes_disjoint and the context-level
       source_memory_reads_disjoint; memory_rel says nothing inside it. *)
    EVERY (\(off,len). len = 0 \/ off + len <= ps'.ps_alloc.sa_spill_base \/
                       ps'.ps_alloc.sa_next_offset <= off \/
                       ps'.ps_alloc.sa_next_offset <= ps'.ps_alloc.sa_spill_base)
      (source_memory_read_ranges inst vs) /\
    generated_plan_state_wf base ps /\
    codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\
    (* Jumps are simulated against the frame invariant (genFrameSim), whose
       statements carry the join-reorder and target-resolution premises a
       jump needs and land at the target block's pc. DJMP resolves the
       selector as a code address and checks the label against its targets. *)
    ~MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    (* EVM compatibility: DUP depth limit. Dischargeable from evm_compatible
       (LOG tc <= 4, INVOKE args bounded by fn arity). Pipeline obligation. *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth after input emission >= operand count.
       Dischargeable from plan_state invariant (stack tracks emitted inputs). *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Every variable input must be owned by the planner: each is either
       shallow enough to duplicate or available from the spill map.
       generated_plan_state_wf is structural and does not imply ownership. *)
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (* Label resolution: all label operands in label_offsets.
       Pipeline obligation from compute_label_offsets over full program. *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
    (* Labels defined in the instruction's own code resolve to their own
       positions (labels are unique in prog). *)
    (!lbl i. i < LENGTH (execute_plan initial_fmp ops) /\
             EL i (execute_plan initial_fmp ops) = AsmLabel lbl ==>
             ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
                   FLOOKUP o2pc off = SOME (as.as_pc + i)) /\
    (* Cross-layer operand evaluation agreement.  In particular, Label
       operands must agree between vs_labels and generated label offsets. *)
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs lo op) /\
    (* DFG alias soundness: planner-equivalent operands denote the same
       runtime word under the current value state and label environment.
       This is an explicit pipeline obligation for alias-only reorder steps. *)
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val vs lo op = operand_val vs lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    (* SSA freshness: output variables not yet in plan state.
       Dischargeable from ssa_form + plan_state invariant
       (plan tracks defined vars, SSA ensures no redefinition). *)
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T)
                inst.inst_outputs) /\
    (* PHI soundness: stack-found phi var evaluates to resolved phi value.
       Dischargeable from block entry invariant: predecessor placed the
       resolved PHI value at the expected stack position. *)
    (!dist prev val_op.
       inst.inst_opcode = PHI /\
       stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
         ps.ps_stack = SOME dist /\
       vs.vs_prev_bb = SOME prev /\
       resolve_phi prev inst.inst_operands = SOME val_op ==>
       operand_val vs lo (stack_peek dist ps.ps_stack) =
         eval_operand val_op vs) /\
    (* Spill well-formedness for prefix ops.
       Dischargeable: provable from generate_inst_plan output
       (plan generator produces spill-well-formed prefixes). *)
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs as /\
    n2w initial_fmp = vs.vs_initial_fmp /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' /\
          inst_memory_safe ps'.ps_alloc inst vs vs' ==>
      ?n as'.
        asm_steps lo o2pc prog n as = AsmOK as' /\
        venom_asm_rel lo ps' vs' as' /\
        (~is_terminator inst.inst_opcode ==>
         as'.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp ops))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  drule_at (Pat `step_inst _ _ _ _ = OK _`) step_inst_assert_ok >>
  simp[] >> strip_tac >>
  drule_all assert_unreachable_plan_decompose >> strip_tac >> gvs[] >>
  `spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled` by
    fs[generated_plan_state_wf_def] >>
  `?st2 rest.
     asm_steps lo o2pc prog
       (LENGTH (execute_plan initial_fmp (inp ++ reo))) as = AsmOK st2 /\
     venom_asm_rel lo p2 vs st2 /\ st2.as_stack = v :: rest /\
     asm_block_at prog st2.as_pc
       (execute_plan initial_fmp
         [SOPushLabel lbl; SOEmit "JUMPI"; SOEmit "INVALID"; SOLabel lbl]) /\
     st2.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp (inp ++ reo))` by
    (irule assert_prepare_full_rel >>
     goal_assum $ drule_at Any >> simp[] >>
     goal_assum $ drule_at Any >> simp[] >>
     goal_assum $ drule_at Any >> simp[] >>
     qexistsl_tac [`next_liveness`, `ASSERT_UNREACHABLE`] >> simp[] >> metis_tac[]) >>
  qpat_x_assum `!lbl' i. _` (qspecl_then
    [`lbl`, `LENGTH (execute_plan initial_fmp (inp ++ reo)) + 3`] mp_tac) >>
  simp[execute_plan_append, execute_plan_def, exec_stack_op_def,
       EL_APPEND_EQN] >> strip_tac >>
  `FLOOKUP o2pc off = SOME (st2.as_pc + 3)` by
    (qpat_x_assum `FLOOKUP o2pc off = _` mp_tac >>
     fs[execute_plan_append, execute_plan_def] >> strip_tac >>
     AP_TERM_TAC >> decide_tac) >>
  `asm_block_at prog st2.as_pc
     [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl]` by
    fs[execute_plan_def, exec_stack_op_def] >>
  drule_all asm_assert_unreachable_nonzero >> strip_tac >>
  qexistsl_tac [`LENGTH (execute_plan initial_fmp (inp ++ reo)) + 3`,
    `st2 with <|as_stack := rest; as_pc := st2.as_pc + 4|>`] >>
  conj_tac
  >- (irule asm_steps_compose_ok >> goal_assum $ drule_at Any >> simp[]) >>
  conj_tac
  >- (irule venom_asm_rel_release_dead_spills >>
      irule venom_asm_rel_fresh_label >> goal_assum $ drule_at Any >>
      irule venom_asm_rel_consume_one >> goal_assum $ drule_at Any >> simp[]) >>
  simp[execute_plan_append, execute_plan_def, exec_stack_op_def] >> decide_tac
QED

(* Close a gen_inst_ok_sim case from its standalone lemma, all of whose
   premises are among gen_inst_ok_sim's (after rpt strip_tac). *)
fun ok_case_lemma_tac th =
  mp_tac th >>
  disch_then (qspecl_then [`fuel`, `ctx`, `lo`, `o2pc`, `prog`, `liveness`,
    `dfg`, `cfg`, `fn`, `inst`, `next_liveness`, `is_halting`,
    `next_is_term`, `bb_label`, `base'`, `ps`, `vs`, `as`, `ops`, `ps'`]
    mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC[] >>
  disch_then (qspec_then `vs'` mp_tac) >> ASM_REWRITE_TAC[];

(* Comprehensive local non-call per-instruction OK simulation.
   Explicit preconditions and guarantees:
   - excludes INVOKE, whose atomic source semantics require context-wide
     callee and return invariants absent from this local theorem
   - requires inst_wf, operand bound, label resolution, prefix_spill_wf
   - provides PC tracking (as'.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp ops))
   These extra preconditions are derivable at block level from
   codegen_ready_fn + MEM inst bb.bb_instructions. *)
(* The frame simulation lemmas cover JMP and JNZ. inst_shape_ok excludes DJMP. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >>
  (* ASSIGN, LOG, ASSERT and ASSERT_UNREACHABLE are the lemmas above. *)
  Cases_on `inst.inst_opcode = ASSIGN`
  >- ok_case_lemma_tac assign_inst_ok_sim >>
  Cases_on `inst.inst_opcode = LOG`
  >- ok_case_lemma_tac log_inst_ok_sim >>
  Cases_on `inst.inst_opcode = ASSERT`
  >- ok_case_lemma_tac assert_inst_ok_sim >>
  Cases_on `inst.inst_opcode = ASSERT_UNREACHABLE`
  >- ok_case_lemma_tac assert_unreachable_inst_ok_sim >>
  (* Retain the symbolic map context of the map-parametric proofs. *)
  qpat_x_assum `o2pc = build_offset_to_pc prog` kall_tac >>
  `plan_slots_bounded base' ps` by fs[generated_plan_state_wf_def] >>
  (* Dispatch on generate_inst_plan cases *)
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[Once generate_inst_plan_def, is_param_opcode_def] >>
  strip_tac >>
  (* is_pre_codegen eliminated by SOME <> NONE *)
  (* Now case split on opcode *)
  Cases_on `inst.inst_opcode = PHI` >- (gvs[] >> suspend "phi") >>
  Cases_on `inst.inst_opcode = OFFSET` >- (gvs[] >> suspend "offset") >>
  Cases_on `inst.inst_opcode = PARAM`
  >- (gvs[is_param_opcode_def] >> suspend "param") >>
  Cases_on `inst.inst_opcode = FMP_PARAM`
  >- (gvs[is_param_opcode_def] >> suspend "fmp_param") >>
  Cases_on `inst.inst_opcode = RETPC_PARAM`
  >- (gvs[is_param_opcode_def] >> suspend "retpc_param") >>
  Cases_on `inst.inst_opcode = INITIAL_FMP`
  >- (gvs[is_param_opcode_def] >> suspend "initial_fmp") >>
  Cases_on `inst.inst_opcode = BUMP`
  >- (gvs[is_param_opcode_def] >> suspend "bump") >>
  `~is_param_opcode inst.inst_opcode` by simp[is_param_opcode_iff] >>
  gvs[] >>
  Cases_on `inst.inst_opcode = NOP`
  >- (
    gvs[] >> imp_res_tac step_inst_nop_ok >> gvs[] >>
    qexistsl_tac [`0`, `as`] >> simp[asm_steps_def, execute_plan_def]
  ) >>
  (* Regular instruction: dispatch by opcode family *)
  Cases_on `inst.inst_opcode = INVOKE` >- gvs[] >>
  Cases_on `venom_to_evm_name inst.inst_opcode`
  >- (
    (* NONE case: ASSIGN, ISTORE, JMP, JNZ, DJMP, LOG, ASSERT, etc. *)
    gvs[] >> suspend "none"
  ) >>
  rename1 `venom_to_evm_name _ = SOME name` >>
  (* SOME name case: 3-phase plan (prefix + emit + postfix) *)
  gvs[] >>
  suspend "some_name"
QED
*)
Theorem gen_inst_ok_sim_reloc:
  !fuel ctx lo o2pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label base ps vs as ops ps'.
    o2pc = build_offset_to_pc prog /\
    inst.inst_opcode <> INVOKE /\
    (* GAS readings are opaque at this level: venom_asm_rel deliberately does
       not relate them to Venom's GAS value.  The frame-aware invariant owns
       GAS, as it owns INVOKE. *)
    inst.inst_opcode <> GAS /\
    (* inst_wf fixes only the output count of the zero-operand reads; extra
       operands would be left on the assembly stack by the EVM opcode. *)
    (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
    (* Source memory reads avoid the compiler-owned spill interval, mirroring
       source_memory_writes_disjoint and the context-level
       source_memory_reads_disjoint; memory_rel says nothing inside it. *)
    EVERY (\(off,len). len = 0 \/ off + len <= ps'.ps_alloc.sa_spill_base \/
                       ps'.ps_alloc.sa_next_offset <= off)
      (source_memory_read_ranges inst vs) /\
    generated_plan_state_wf base ps /\
    codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\
    (* Jumps are simulated against the frame invariant (genFrameSim), whose
       statements carry the join-reorder and target-resolution premises a
       jump needs and land at the target block's pc. DJMP resolves the
       selector as a code address and checks the label against its targets. *)
    ~MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    (* The EVM has LOG0 to LOG4 only; inst_wf allows larger topic counts. *)
    (inst.inst_opcode = LOG ==>
     ?tc rest. inst.inst_operands = Lit tc :: rest /\ w2n tc <= 4) /\
    (* ASSERT's failure branch pushes the shared revert label. *)
    (inst.inst_opcode = ASSERT ==> IS_SOME (FLOOKUP lo "revert")) /\
    (* EVM compatibility: DUP depth limit. Dischargeable from evm_compatible
       (LOG tc <= 4, INVOKE args bounded by fn arity). Pipeline obligation. *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth after input emission >= operand count.
       Dischargeable from plan_state invariant (stack tracks emitted inputs). *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Every variable input must be owned by the planner: each is either
       shallow enough to duplicate or available from the spill map.
       generated_plan_state_wf is structural and does not imply ownership. *)
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (* Label resolution: all label operands in label_offsets.
       Pipeline obligation from compute_label_offsets over full program. *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
    (* Labels defined in the instruction's own code resolve to their own
       positions (labels are unique in prog). *)
    (!lbl i. i < LENGTH (execute_plan initial_fmp ops) /\
             EL i (execute_plan initial_fmp ops) = AsmLabel lbl ==>
             ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
                   FLOOKUP o2pc off = SOME (as.as_pc + i)) /\
    (* Cross-layer operand evaluation agreement.  In particular, Label
       operands must agree between vs_labels and generated label offsets. *)
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs lo op) /\
    (* DFG alias soundness: planner-equivalent operands denote the same
       runtime word under the current value state and label environment.
       This is an explicit pipeline obligation for alias-only reorder steps. *)
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val vs lo op = operand_val vs lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    (* SSA freshness: output variables not yet in plan state.
       Dischargeable from ssa_form + plan_state invariant
       (plan tracks defined vars, SSA ensures no redefinition). *)
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T)
                inst.inst_outputs) /\
    (* PHI soundness: stack-found phi var evaluates to resolved phi value.
       Dischargeable from block entry invariant: predecessor placed the
       resolved PHI value at the expected stack position. *)
    (!dist prev val_op.
       inst.inst_opcode = PHI /\
       stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
         ps.ps_stack = SOME dist /\
       vs.vs_prev_bb = SOME prev /\
       resolve_phi prev inst.inst_operands = SOME val_op ==>
       operand_val vs lo (stack_peek dist ps.ps_stack) =
         eval_operand val_op vs) /\
    (* A spill offset is pushed as a constant, so it fits in a word
       (codegen_assembly's assembly_target_safe gives this).  The
       prefix_spill_wf premise covers FRONT ops only, so it says nothing
       about a plan that ends in a restore, as an ASSIGN of a spilled
       variable's plan does. *)
    (!off. MEM (SORestore off) ops ==> off < dimword (:256)) /\
    (* Spill well-formedness for prefix ops.
       Dischargeable: provable from generate_inst_plan output
       (plan generator produces spill-well-formed prefixes). *)
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs as /\
    initial_fmp < dimword (:256) /\
    n2w initial_fmp = vs.vs_initial_fmp /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' /\
          inst_memory_safe ps'.ps_alloc inst vs vs' ==>
      ?n as'.
        asm_steps lo o2pc prog n as = AsmOK as' /\
        venom_asm_rel lo ps' vs' as' /\
        (~is_terminator inst.inst_opcode ==>
         as'.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp ops))
Proof
  rpt strip_tac >>
  `EVERY (\(off,len). len = 0 \/ off + len <= ps'.ps_alloc.sa_spill_base \/
             ps'.ps_alloc.sa_next_offset <= off \/
             ps'.ps_alloc.sa_next_offset <= ps'.ps_alloc.sa_spill_base)
     (source_memory_read_ranges inst vs)` by
    (gvs[EVERY_MEM, pairTheory.FORALL_PROD] >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  Cases_on `inst.inst_opcode = ASSIGN`
  >- ok_case_lemma_tac assign_inst_ok_sim >>
  Cases_on `inst.inst_opcode = LOG`
  >- ok_case_lemma_tac log_inst_ok_sim >>
  Cases_on `inst.inst_opcode = ASSERT`
  >- ok_case_lemma_tac assert_inst_ok_sim >>
  Cases_on `inst.inst_opcode = ASSERT_UNREACHABLE`
  >- ok_case_lemma_tac assert_unreachable_inst_ok_sim >>
  (* The cases below work for an arbitrary offset-to-PC map. *)
  qpat_x_assum `o2pc = build_offset_to_pc prog` kall_tac >>
  `plan_slots_bounded base' ps` by fs[generated_plan_state_wf_def] >>
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[Once generate_inst_plan_def, is_param_opcode_def] >>
  strip_tac >>
  Cases_on `inst.inst_opcode = PHI` >- (gvs[] >> suspend "phi") >>
  Cases_on `inst.inst_opcode = OFFSET` >- (gvs[] >> suspend "offset") >>
  Cases_on `inst.inst_opcode = PARAM`
  >- (gvs[is_param_opcode_def] >> suspend "param") >>
  Cases_on `inst.inst_opcode = FMP_PARAM`
  >- (gvs[is_param_opcode_def] >> suspend "fmp_param") >>
  Cases_on `inst.inst_opcode = RETPC_PARAM`
  >- (gvs[is_param_opcode_def] >> suspend "retpc_param") >>
  Cases_on `inst.inst_opcode = INITIAL_FMP`
  >- (gvs[is_param_opcode_def] >> suspend "initial_fmp") >>
  Cases_on `inst.inst_opcode = BUMP`
  >- (gvs[is_param_opcode_def] >> suspend "bump") >>
  `~is_param_opcode inst.inst_opcode` by simp[is_param_opcode_iff] >>
  gvs[] >>
  Cases_on `inst.inst_opcode = NOP`
  >- (gvs[] >> imp_res_tac step_inst_nop_ok >> gvs[] >>
      qexistsl [`0`, `as`] >> simp[asm_steps_def, execute_plan_def]) >>
  Cases_on `venom_to_evm_name inst.inst_opcode`
  >- (gvs[] >> suspend "none") >>
  rename1 `venom_to_evm_name _ = SOME name` >>
  gvs[] >> suspend "some_name"
QED

Resume gen_inst_ok_sim_reloc[phi]:
  (* Extract vs' from step_inst PHI = OK vs' *)
  `?out prev val_op v.
     inst.inst_outputs = [out] /\
     vs.vs_prev_bb = SOME prev /\
     resolve_phi prev inst.inst_operands = SOME val_op /\
     eval_operand val_op vs = SOME v /\
     vs' = update_var out v vs` by (
    qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
    simp[Once step_inst_def] >>
    `inst.inst_opcode <> INVOKE` by simp[] >> simp[] >>
    simp[step_inst_base_def] >>
    `?h. inst.inst_outputs = [h]` by (
      qpat_x_assum `inst_wf _` mp_tac >>
      simp[inst_wf_def] >>
      Cases_on `inst.inst_outputs` >> simp[] >>
      Cases_on `t` >> simp[]) >>
    simp[] >>
    Cases_on `vs.vs_prev_bb` >> simp[] >>
    Cases_on `resolve_phi x inst.inst_operands` >> simp[] >>
    Cases_on `eval_operand x' vs` >> simp[] >>
    strip_tac >> gvs[] >>
    metis_tac[]) >>
  gvs[] >>
  (* Unfold generate_phi_plan and case split *)
  qpat_x_assum `generate_phi_plan _ _ _ _ = _` mp_tac >>
  simp[generate_phi_plan_def, LET_THM] >>
  suspend "phi_cases"
QED

Resume gen_inst_ok_sim_reloc[phi_cases]:
  strip_tac >>
  Cases_on `stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
              ps.ps_stack`
  >- (
    (* NONE case: ops = [], ps' = ps *)
    gvs[] >>
    Q.EXISTS_TAC `0` >> Q.EXISTS_TAC `as` >>
    simp[asm_steps_def, execute_plan_def] >>
    irule venom_asm_rel_update_var >>
    gvs[EVERY_MEM] >>
    rpt strip_tac >> res_tac >> gvs[]
  )
  >- (
    (* SOME dist case: stack has a phi var at depth x *)
    gvs[] >> pairarg_tac >> gvs[] >>
    `x < LENGTH ps.ps_stack` by
      (fs[stack_get_phi_depth_def] >> drule stack_find_bound >> simp[]) >>
    `stack_peek x ps.ps_stack <> dead_stack_marker` by
      (drule stack_get_phi_depth_var_not_marker >> simp[]) >>
    qpat_x_assum `(if _ then _ else _) = _` mp_tac >>
    IF_CASES_TAC >> simp[] >> strip_tac >> gvs[]
    >- suspend "phi_live"
    >- suspend "phi_dead"
  )
QED

Resume gen_inst_ok_sim_reloc[phi_dead]:
  `venom_asm_rel lo
     (ps with ps_stack := stack_poke x (Var out) ps.ps_stack)
     (update_var out v vs) as` by
    (irule venom_asm_rel_poke_update_var >> simp[]) >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >>
  IF_CASES_TAC >> simp[]
  >- suspend "phi_dead_pop"
  >> strip_tac >> gvs[] >>
  qexistsl [`0`, `as`] >>
  simp[asm_steps_def, execute_plan_def, exec_stack_op_def]
QED

Resume gen_inst_ok_sim_reloc[phi_dead_pop]:
  pairarg_tac >> strip_tac >> gvs[] >>
  `?k. stack_get_depth (Var out)
      (stack_poke x (Var out) ps.ps_stack) = SOME k` by
    (Cases_on `stack_get_depth (Var out)
       (stack_poke x (Var out) ps.ps_stack)` >> simp[] >>
     fs[stack_get_depth_NONE] >>
     first_x_assum (qspec_then `x` mp_tac) >>
     simp[stack_peek_def, stack_poke_def, EL_LUPDATE]) >>
  `pop_ops <> []` by
    (qspec_then `Var out` mp_tac phi_popmany_singleton >>
     disch_then (qspec_then
       `ps with ps_stack := stack_poke x (Var out) ps.ps_stack` mp_tac) >>
     simp[LET_THM] >>
     pairarg_tac >> gvs[] >> strip_tac >> gvs[]) >>
  `~MEM (Var out) ps.ps_stack /\
   ~(Var out IN FDOM ps.ps_spilled)` by
    (gvs[EVERY_MEM] >> conj_tac >> strip_tac >> res_tac >> gvs[]) >>
  drule_all phi_poke_cleanup_handoff >> simp[LET_THM] >> strip_tac >>
  `asm_block_at prog as.as_pc (execute_plan initial_fmp pop_ops)` by
    fs[execute_plan_def, exec_stack_op_def] >>
  qspecl_then [`Var out`,
    `ps with ps_stack := stack_poke x (Var out) ps.ps_stack`]
    mp_tac phi_popmany_singleton_sim >> simp[] >>
  disch_then drule_all >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  qexistsl [`LENGTH (execute_plan initial_fmp pop_ops)`, `st'`] >>
  simp[execute_plan_def, exec_stack_op_def]
QED

Resume gen_inst_ok_sim_reloc[phi_live]:
  pairarg_tac >> gvs[] >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >>
  IF_CASES_TAC >> simp[]
  >- suspend "phi_live_pop"
  >> strip_tac >> gvs[] >>
  `prefix_spill_wf initial_fmp lo dup_ops ps` by
    fs[FRONT_APPEND_NOT_NIL, FRONT_DEF] >>
  drule_all phi_dup_rename_sim >>
  disch_then (qspecl_then [`o2pc`] mp_tac) >>
  strip_tac >> qexistsl [`LENGTH (execute_plan initial_fmp dup_ops)`, `mid`] >>
  simp[execute_plan_append, execute_plan_def, exec_stack_op_def]
QED

Resume gen_inst_ok_sim_reloc[phi_live_pop]:
  pairarg_tac >> strip_tac >> gvs[] >>
  `ps1.ps_stack = ps.ps_stack ++ [stack_peek x ps.ps_stack]` by
    (drule do_dup_stack_exact >> simp[]) >>
  `stack_poke 0 (Var out) ps1.ps_stack = ps.ps_stack ++ [Var out]` by
    simp[stack_poke_def, LUPDATE_APPEND2] >>
  qpat_x_assum `popmany_plan _ _ = _` mp_tac >>
  simp[popmany_plan_def, is_contiguous_top_def, stack_get_depth_def,
       stack_find_def, REVERSE_APPEND, stack_pop_def,
       sortingTheory.QSORT_DEF, sortingTheory.PARTITION_DEF,
       sortingTheory.PART_DEF, popmany_individual_def, do_swap_def] >>
  strip_tac >> gvs[] >>
  `prefix_spill_wf initial_fmp lo dup_ops ps` by
    (qpat_x_assum `prefix_spill_wf _ _ _ _` mp_tac >>
     simp[FRONT_APPEND_NOT_NIL, FRONT_DEF] >>
     metis_tac[prefix_spill_wf_prefix]) >>
  `asm_block_at prog as.as_pc
     (execute_plan initial_fmp (dup_ops ++ [SOPoke 0 (Var out); SOPop 1]))` by
    fs[execute_plan_append, execute_plan_def, exec_stack_op_def] >>
  drule_all phi_dup_rename_sim >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  suspend "phi_live_pop_finish"
QED

Resume gen_inst_ok_sim_reloc[phi_live_pop_finish]:
  `asm_block_at prog mid.as_pc (execute_plan initial_fmp [SOPop 1])` by
    gvs[execute_plan_def, exec_stack_op_def] >>
  qspecl_then [`[SOPop 1]`, `initial_fmp`, `lo`, `o2pc`, `prog`,
    `ps1 with ps_stack := stack_poke 0 (Var out) ps1.ps_stack`,
    `update_var out v vs`, `mid`] mp_tac simple_prefix_venom_asm_rel >>
  (impl_tac >-
    simp[is_simple_stack_op_def, prefix_wf_def, stack_op_wf_def,
         stack_poke_def]) >>
  strip_tac >>
  qexistsl [`LENGTH (execute_plan initial_fmp dup_ops) +
              LENGTH (execute_plan initial_fmp [SOPop 1])`, `st'`] >>
  conj_tac
  >- (irule asm_steps_compose_ok >> qexists `mid` >> simp[]) >>
  gvs[apply_simple_ops_def, apply_simple_op_def, stack_pop_def,
      execute_plan_append, execute_plan_def, exec_stack_op_def]
QED

Resume gen_inst_ok_sim_reloc[offset]:
  drule_all inst_wf_offset_shape >> strip_tac >> gvs[] >>
  qpat_x_assum `generate_offset_plan _ _ = _` mp_tac >>
  simp[generate_offset_plan_def] >> strip_tac >> gvs[] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_def, exec_pure2_def,
       eval_operand_def] >>
  strip_tac >> gvs[] >>
  `?off. FLOOKUP lo lbl = SOME off` by
    (Cases_on `FLOOKUP lo lbl` >> gvs[compute_operands_def]) >>
  `FLOOKUP vs.vs_labels lbl = SOME (n2w off)` by
    (qpat_x_assum `!op. MEM op (compute_operands inst) ==> _`
       (qspec_then `Label lbl` mp_tac) >>
     simp[compute_operands_def, eval_operand_def, operand_val_def]) >>
  gvs[] >>
  `v + n2w off = n2w (off + w2n v)` by
    simp[wordsTheory.word_add_def, arithmeticTheory.ADD_COMM] >>
  `~MEM (Var out) ps.ps_stack` by
    (strip_tac >>
     qpat_x_assum `EVERY _ ps.ps_stack`
       (fn th => mp_tac (REWRITE_RULE [EVERY_MEM] th)) >>
     disch_then (qspec_then `Var out` mp_tac) >> gvs[]) >>
  `Var out NOTIN FDOM ps.ps_spilled` by
    (strip_tac >>
     qpat_x_assum `!op. op IN FDOM _ ==> _`
       (qspec_then `Var out` mp_tac) >> simp[]) >>
  qspecl_then [`lo`, `o2pc`, `prog`, `ps`, `vs`, `as`, `lbl`,
               `w2n v`, `off`] mp_tac simple_op_push_ofst >>
  (impl_tac >-
    (ASM_REWRITE_TAC[] >>
     qpat_x_assum `asm_block_at _ _ (execute_plan _ _)` mp_tac >>
     simp[execute_plan_def, exec_stack_op_def])) >>
  strip_tac >>
  `venom_asm_rel lo
      (ps with ps_stack := stack_push (Var out) ps.ps_stack)
      (update_var out (v + n2w off) vs) st'` by
    (simp[stack_push_def] >>
     irule venom_asm_rel_push_lit_as_fresh_var >>
     ASM_REWRITE_TAC[]) >>
  qexistsl [`1`, `st'`] >> ASM_REWRITE_TAC[] >>
  simp[execute_plan_def, exec_stack_op_def]
QED

Resume gen_inst_ok_sim_reloc[param]:
  qexistsl [`0`, `as`] >> simp[asm_steps_def, execute_plan_def] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  qpat_x_assum `inst_wf inst` mp_tac >>
  simp[inst_wf_def] >> strip_tac >> gvs[] >>
  `?out. inst.inst_outputs = [out]` by
    (Cases_on `inst.inst_outputs` >> fs[] >> Cases_on `t` >> fs[]) >>
  gvs[step_inst_base_def, compute_operands_def, eval_operand_def] >>
  gvs[AllCaseEqs()] >> strip_tac >> gvs[] >>
  PURE_REWRITE_TAC[venom_asm_rel_def] >>
  rpt conj_tac
  >- (irule plan_stack_rel_update_var >> fs[venom_asm_rel_def])
  >- (irule plan_spill_rel_update_var >> fs[venom_asm_rel_def])
  >> fs[venom_asm_rel_def, update_var_def]
QED

Resume gen_inst_ok_sim_reloc[fmp_param]:
  qexistsl [`0`, `as`] >> simp[asm_steps_def, execute_plan_def] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  qpat_x_assum `inst_wf inst` mp_tac >>
  simp[inst_wf_def] >> strip_tac >> gvs[] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  qpat_x_assum `inst.inst_opcode = FMP_PARAM`
    (fn th => PURE_REWRITE_TAC[th]) >>
  asm_simp_tac (srw_ss()) [] >>
  gvs[AllCaseEqs()] >> strip_tac >> gvs[] >>
  PURE_REWRITE_TAC[venom_asm_rel_def] >>
  rpt conj_tac
  >- (irule plan_stack_rel_update_var >> fs[venom_asm_rel_def])
  >- (irule plan_spill_rel_update_var >> fs[venom_asm_rel_def])
  >> fs[venom_asm_rel_def, update_var_def]
QED

Resume gen_inst_ok_sim_reloc[retpc_param]:
  qexistsl [`0`, `as`] >> simp[asm_steps_def, execute_plan_def] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  qpat_x_assum `inst_wf inst` mp_tac >>
  simp[inst_wf_def] >> strip_tac >> gvs[] >>
  gvs[step_inst_base_def, compute_operands_def, eval_operand_def] >>
  gvs[AllCaseEqs()] >> strip_tac >> gvs[] >>
  PURE_REWRITE_TAC[venom_asm_rel_def] >>
  rpt conj_tac
  >- (irule plan_stack_rel_update_var >> fs[venom_asm_rel_def])
  >- (irule plan_spill_rel_update_var >> fs[venom_asm_rel_def])
  >> fs[venom_asm_rel_def, update_var_def]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >>
  qspecl_then [`lo`, `o2pc`, `prog`, `ps`, `vs`, `as`, `initial_fmp`]
    mp_tac initial_fmp_push_venom_asm_rel >>
  (impl_tac >-
    (qpat_x_assum `asm_block_at _ _ (execute_plan _ _)` mp_tac >>
     simp[execute_plan_def, exec_stack_op_def])) >>
  strip_tac >> qexists_tac `st'` >> ASM_REWRITE_TAC[] >>
  gvs[venom_asm_rel_def, update_var_def] >>
  conj_tac
  >- (`plan_stack_rel lo (update_var out vs.vs_initial_fmp vs)
          (SNOC (Lit vs.vs_initial_fmp) ps.ps_stack) st'.as_stack` by
        (irule plan_stack_rel_update_var >>
         simp[EVERY_MEM] >> rpt strip_tac >>
         Cases_on `op` >> gvs[] >> metis_tac[]) >>
      qpat_x_assum `plan_stack_rel lo (update_var out vs.vs_initial_fmp vs)
          (SNOC (Lit vs.vs_initial_fmp) ps.ps_stack) st'.as_stack` mp_tac >>
      simp[update_var_def, plan_stack_rel_def, LENGTH_SNOC] >> strip_tac >>
      rw[plan_stack_rel_def, LENGTH_SNOC] >>
      first_x_assum (qspec_then `i` mp_tac) >>
      Cases_on `i` >>
      simp[REVERSE_SNOC, operand_val_def, lookup_var_def,
           dead_stack_marker_def, finite_mapTheory.FLOOKUP_UPDATE])
  >- (`plan_spill_rel lo (update_var out vs.vs_initial_fmp vs)
          ps.ps_spilled st'.as_memory` by
        (irule plan_spill_rel_update_var >>
         simp[] >> rpt strip_tac >> Cases_on `op` >> gvs[] >>
         metis_tac[]) >>
      gvs[update_var_def])
QED
*)
Theorem initial_fmp_emit_update_var_bridge:
  !lo o2pc prog ps vs as initial_fmp out bound.
    venom_asm_rel lo ps vs as /\
    ~MEM (Var out) ps.ps_stack /\
    Var out NOTIN FDOM ps.ps_spilled /\
    n2w initial_fmp = vs.vs_initial_fmp /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp [SOInitialFmp bound]) ==>
    ?as'.
      asm_steps lo o2pc prog 1 as = AsmOK as' /\
      venom_asm_rel lo
        (ps with ps_stack := SNOC (Var out) ps.ps_stack)
        (update_var out (n2w (initial_fmp_value initial_fmp bound)) vs) as' /\
      as'.as_pc = as.as_pc + 1
Proof
  rpt strip_tac >>
  `?st. asm_steps lo o2pc prog 1 as = AsmOK st /\
        venom_asm_rel lo
          (ps with ps_stack := SNOC
             (Lit (n2w (initial_fmp_value initial_fmp bound))) ps.ps_stack)
          vs st /\
        st.as_pc = as.as_pc + 1` by
    (irule initial_fmp_push_venom_asm_rel >>
     fs[execute_plan_singleton, exec_stack_op_def]) >>
  qexists `st` >> simp[] >>
  irule venom_asm_rel_push_lit_as_fresh_var >> simp[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
(*
Resume gen_inst_ok_sim_reloc[initial_fmp]:
  qpat_x_assum `inst_wf inst` mp_tac >>
  simp[inst_wf_def] >> strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_def] >>
  qpat_x_assum `generate_regular_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_regular_inst_plan_def, compute_operands_def,
       python_stack_operands_def,
       ir_specific_operand_order_def, is_commutative_def,
       generate_emit_ops_def] >>
  `?out. inst.inst_outputs = [out]` by (
    Cases_on `inst.inst_outputs` >> fs[] >> Cases_on `t` >> fs[]) >>
  gvs[] >> rpt strip_tac >>
  `~MEM (Var out) ps.ps_stack` by (
    qpat_x_assum `EVERY _ ps.ps_stack`
      (fn th => assume_tac (REWRITE_RULE [EVERY_MEM] th)) >>
    strip_tac >>
    qpat_x_assum `!op. MEM op ps.ps_stack ==> _`
      (qspec_then `Var out` mp_tac) >>
    simp[]) >>
  `Var out NOTIN FDOM ps.ps_spilled` by (
    strip_tac >> qpat_x_assum `!op. op IN FDOM _ ==> _`
      (qspec_then `Var out` mp_tac) >> simp[]) >>
  Cases_on `is_halting`
  >- (reverse (Cases_on `MEM out next_liveness`)
      >- (gvs[initial_fmp_dead_popmany] >>
          qspecl_then [`lo`, `o2pc`, `prog`, `ps`, `vs`, `as`,
            `initial_fmp`, `out`] mp_tac initial_fmp_emit_update_var_bridge >>
          (impl_tac >- ASM_REWRITE_TAC[]) >> strip_tac >>
          qexistsl [`1`, `as'`] >> ASM_REWRITE_TAC[] >>
          conj_tac
          >- (irule venom_asm_rel_release_dead_spills >>
              simp[stack_push_def, stack_pop_def]) >>
          simp[execute_plan_def, exec_stack_op_def]) >>
      gvs[initial_fmp_dead_popmany] >>
      pairarg_tac >> gvs[] >>
      `generated_plan_state_wf base'
         (ps with ps_stack := stack_push (Var out) (stack_pop 0 ps.ps_stack))` by
        (simp[stack_pop_def] >> irule generated_plan_state_wf_push >>
         ASM_REWRITE_TAC[]) >>
      qspecl_then [`lo`, `o2pc`, `prog`, `ps`, `vs`, `as`,
        `initial_fmp`, `out`] mp_tac initial_fmp_emit_update_var_bridge >>
      (impl_tac >-
        (ASM_REWRITE_TAC[] >>
         qpat_x_assum `asm_block_at _ _ (execute_plan _ _)` mp_tac >>
         simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons])) >>
      strip_tac >>
      `prefix_spill_wf initial_fmp lo (FRONT opt_ops)
         (ps with ps_stack := stack_push (Var out) (stack_pop 0 ps.ps_stack))` by
        (Cases_on `opt_ops`
         >- simp[prefix_spill_wf_def] >>
         qpat_x_assum `optimistic_swap_plan _ _ _ _ _ = _` mp_tac >>
         simp[optimistic_swap_plan_def] >>
         rpt (IF_CASES_TAC >> gvs[]) >>
         CASE_TAC >> gvs[] >> strip_tac >>
         `x < LENGTH
            (stack_push (Var out) (stack_pop 0 ps.ps_stack))` by
           metis_tac[stack_get_depth_bound] >>
         `prefix_spill_wf initial_fmp lo (h::t)
            (ps with ps_stack :=
               stack_push (Var out) (stack_pop 0 ps.ps_stack))` by
           (irule generated_do_swap_initial_fmp_front_transport >>
            simp[SF SFY_ss] >>
            qexistsl [`x`, `ps9`] >> ASM_REWRITE_TAC[] >>
            qpat_x_assum `x < LENGTH (stack_push _ _)` mp_tac >>
            simp[stack_push_def, stack_pop_def]) >>
         `h::t = FRONT (h::t) ++ [LAST (h::t)]` by
           simp[APPEND_FRONT_LAST] >>
         metis_tac[prefix_spill_wf_prefix]) >>
      `venom_asm_rel lo
         (ps with ps_stack := stack_push (Var out) (stack_pop 0 ps.ps_stack))
         (update_var out vs.vs_initial_fmp vs) as'` by
        (qpat_x_assum `venom_asm_rel lo (ps with ps_stack := SNOC _ _) _ _`
           mp_tac >> simp[stack_push_def, stack_pop_def]) >>
      `asm_block_at prog as'.as_pc (execute_plan initial_fmp opt_ops)` by
        (qpat_x_assum `asm_block_at prog as.as_pc _` mp_tac >>
         simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons] >>
         ASM_REWRITE_TAC[]) >>
      drule optimistic_swap_plan_postfix_sim >>
      disch_then drule >> disch_then drule >> disch_then drule >>
      disch_then drule >> strip_tac >>
      first_x_assum (qspec_then `o2pc` strip_assume_tac) >>
      `venom_asm_rel lo (release_dead_spills next_liveness ps9)
         (update_var out vs.vs_initial_fmp vs) st'` by
        (irule venom_asm_rel_release_dead_spills >> ASM_REWRITE_TAC[]) >>
      qexistsl [`1 + LENGTH (execute_plan initial_fmp opt_ops)`, `st'`] >>
      gvs[asm_steps_add, execute_plan_def, exec_stack_op_def]) >>
  Cases_on `MEM out next_liveness`
  >- (gvs[initial_fmp_dead_popmany, popmany_plan_def] >>
      pairarg_tac >> gvs[] >>
      `generated_plan_state_wf base'
         (ps with ps_stack := stack_push (Var out) (stack_pop 0 ps.ps_stack))` by
        (simp[stack_pop_def] >> irule generated_plan_state_wf_push >>
         ASM_REWRITE_TAC[]) >>
      qspecl_then [`lo`, `o2pc`, `prog`, `ps`, `vs`, `as`,
        `initial_fmp`, `out`] mp_tac initial_fmp_emit_update_var_bridge >>
      (impl_tac >-
        (ASM_REWRITE_TAC[] >>
         qpat_x_assum `asm_block_at _ _ (execute_plan _ _)` mp_tac >>
         simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons])) >>
      strip_tac >>
      `prefix_spill_wf initial_fmp lo (FRONT opt_ops)
         (ps with ps_stack := stack_push (Var out) (stack_pop 0 ps.ps_stack))` by
        (Cases_on `opt_ops`
         >- simp[prefix_spill_wf_def] >>
         qpat_x_assum `optimistic_swap_plan _ _ _ _ _ = _` mp_tac >>
         simp[optimistic_swap_plan_def] >>
         rpt (IF_CASES_TAC >> gvs[]) >>
         CASE_TAC >> gvs[] >> strip_tac >>
         `x < LENGTH
            (stack_push (Var out) (stack_pop 0 ps.ps_stack))` by
           metis_tac[stack_get_depth_bound] >>
         `prefix_spill_wf initial_fmp lo (h::t)
            (ps with ps_stack :=
               stack_push (Var out) (stack_pop 0 ps.ps_stack))` by
           (irule generated_do_swap_initial_fmp_front_transport >>
            simp[SF SFY_ss] >>
            qexistsl [`x`, `ps9`] >> ASM_REWRITE_TAC[] >>
            qpat_x_assum `x < LENGTH (stack_push _ _)` mp_tac >>
            simp[stack_push_def, stack_pop_def]) >>
         `h::t = FRONT (h::t) ++ [LAST (h::t)]` by
           simp[APPEND_FRONT_LAST] >>
         metis_tac[prefix_spill_wf_prefix]) >>
      `venom_asm_rel lo
         (ps with ps_stack := stack_push (Var out) (stack_pop 0 ps.ps_stack))
         (update_var out vs.vs_initial_fmp vs) as'` by
        (qpat_x_assum `venom_asm_rel lo (ps with ps_stack := SNOC _ _) _ _`
           mp_tac >> simp[stack_push_def, stack_pop_def]) >>
      `asm_block_at prog as'.as_pc (execute_plan initial_fmp opt_ops)` by
        (qpat_x_assum `asm_block_at prog as.as_pc _` mp_tac >>
         simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons] >>
         ASM_REWRITE_TAC[]) >>
      drule optimistic_swap_plan_postfix_sim >>
      disch_then drule >> disch_then drule >> disch_then drule >>
      disch_then drule >> strip_tac >>
      first_x_assum (qspec_then `o2pc` strip_assume_tac) >>
      `venom_asm_rel lo (release_dead_spills next_liveness ps9)
         (update_var out vs.vs_initial_fmp vs) st'` by
        (irule venom_asm_rel_release_dead_spills >> ASM_REWRITE_TAC[]) >>
      qexistsl [`1 + LENGTH (execute_plan initial_fmp opt_ops)`, `st'`] >>
      gvs[asm_steps_add, execute_plan_def, exec_stack_op_def]) >>
  gvs[initial_fmp_dead_popmany, stack_push_def, stack_pop_def] >>
  qspecl_then [`lo`, `o2pc`, `prog`, `ps`, `vs`, `as`,
    `initial_fmp`, `out`] mp_tac initial_fmp_emit_update_var_bridge >>
  (impl_tac >-
    (ASM_REWRITE_TAC[] >>
     qpat_x_assum `asm_block_at _ _ (execute_plan _ _)` mp_tac >>
     simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons])) >>
  strip_tac >>
  `asm_block_at prog as'.as_pc (execute_plan initial_fmp [SOPop 1])` by
    (qpat_x_assum `asm_block_at prog as.as_pc _` mp_tac >>
     simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons] >>
     ASM_REWRITE_TAC[]) >>
  qspecl_then [`lo`, `o2pc`, `prog`, `initial_fmp`, `next_liveness`,
    `[SOPop 1]`,
    `ps with ps_stack := stack_push (Var out) (stack_pop 0 ps.ps_stack)`,
    `ps`, `release_dead_spills next_liveness ps`,
    `update_var out vs.vs_initial_fmp vs`, `as'`]
    mp_tac initial_fmp_generated_postfix_sim >>
  impl_tac
  >- (ASM_REWRITE_TAC[] >>
      simp[prefix_wf_def, stack_op_wf_def, is_prefix_op_def,
           prefix_spill_wf_def, spill_op_wf_def,
           apply_prefix_ops_def, apply_prefix_op_def, apply_simple_op_def,
           stack_push_def, stack_pop_def, SNOC_APPEND, TAKE_APPEND1,
           plan_state_component_equality] >>
      qpat_x_assum `venom_asm_rel lo (ps with ps_stack := SNOC _ _) _ _`
        mp_tac >> simp[SNOC_APPEND]) >>
  strip_tac >>
  qexistsl [`1 + LENGTH (execute_plan initial_fmp [SOPop 1])`, `as''`] >>
  gvs[asm_steps_add, execute_plan_def, exec_stack_op_def]
QED
*)
*)
Resume gen_inst_ok_sim_reloc[initial_fmp]:
  `?bound out. inst.inst_operands = [Lit bound] /\ inst.inst_outputs = [out]` by
    (qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def, LENGTH_EQ_1] >>
     metis_tac[]) >>
  `w2n vs.vs_initial_fmp = initial_fmp` by
    (qpat_x_assum `n2w initial_fmp = _`
       (mp_tac o SYM o AP_TERM ``w2n : bytes32 -> num``) >>
     simp[arithmeticTheory.LESS_MOD]) >>
  `vs' = update_var out (n2w (initial_fmp_value initial_fmp (w2n bound))) vs` by
    (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs]) >>
  `~MEM (Var out) ps.ps_stack /\ Var out NOTIN FDOM ps.ps_spilled` by
    (conj_tac >> strip_tac
     >- (qpat_assum `EVERY _ ps.ps_stack`
           (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         disch_then (qspec_then `Var out` mp_tac) >> simp[])
     >- (qpat_assum `!op. op IN FDOM ps.ps_spilled ==> _`
           (qspec_then `Var out` mp_tac) >> simp[])) >>
  qabbrev_tac `emit = ps with ps_stack := SNOC (Var out) ps.ps_stack` >>
  qabbrev_tac `push = SOInitialFmp (w2n bound)` >>
  `?tail q. ops = push :: tail /\ ps' = release_dead_spills next_liveness q /\
    (if MEM out next_liveness then
       optimistic_swap_plan dfg inst next_liveness next_is_term emit = (tail,q)
     else if is_halting then tail = [] /\ q = emit
     else tail = [SOPop 1] /\ q = ps)` by
    (qpat_x_assum `generate_regular_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     Cases_on `MEM out next_liveness` >> Cases_on `is_halting` >>
     simp[generate_regular_inst_plan_def, compute_operands_def,
          generate_emit_ops_def, stack_pop_def, stack_push_def, Abbr `push`,
          Abbr `emit`, cj 1 popmany_plan_def, initial_fmp_dead_popmany] >>
     TRY (pairarg_tac >> simp[]) >> metis_tac[]) >>
  `asm_block_at prog as.as_pc (execute_plan initial_fmp [push]) /\
   asm_block_at prog (as.as_pc + 1) (execute_plan initial_fmp tail)` by
    (qpat_x_assum `asm_block_at _ _ _` mp_tac >>
     simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons, Abbr `push`]) >>
  `?mid. asm_steps lo o2pc prog 1 as = AsmOK mid /\
         venom_asm_rel lo emit vs' mid /\ mid.as_pc = as.as_pc + 1` by
    (simp[Abbr `emit`] >> irule initial_fmp_emit_update_var_bridge >>
     fs[Abbr `push`]) >>
  `asm_block_at prog mid.as_pc (execute_plan initial_fmp tail)` by simp[] >>
  `?st. asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp tail)) mid = AsmOK st /\
        venom_asm_rel lo q vs' st /\
        st.as_pc = mid.as_pc + LENGTH (execute_plan initial_fmp tail)` by
    (Cases_on `MEM out next_liveness`
     >- (qpat_x_assum `if MEM out next_liveness then _ else _` mp_tac >>
         simp[] >> disch_tac >>
         `generated_plan_state_wf base' emit` by
           (simp[Abbr `emit`, GSYM stack_push_def] >>
            irule generated_plan_state_wf_push >> simp[]) >>
         `prefix_spill_wf initial_fmp lo (FRONT tail) emit` by
           (Cases_on `tail` >- simp[prefix_spill_wf_def] >>
            qpat_x_assum `optimistic_swap_plan _ _ _ _ _ = _` mp_tac >>
            simp[optimistic_swap_plan_def] >> rpt (IF_CASES_TAC >> simp[]) >>
            CASE_TAC >> simp[] >> strip_tac >>
            rename1 `stack_get_depth _ emit.ps_stack = SOME dist` >>
            `dist < LENGTH emit.ps_stack` by metis_tac[stack_get_depth_bound] >>
            `prefix_spill_wf initial_fmp lo (h::t) emit` by
              (irule generated_do_swap_initial_fmp_front_transport >>
               conj_tac >- (qexistsl [`dist`, `q`] >> simp[]) >>
               conj_tac >- (qexists `base'` >> simp[]) >>
               qexistsl [`w2n bound`, `ps`] >> fs[Abbr `push`]) >>
            irule prefix_spill_wf_prefix >> qexists `[LAST (h::t)]` >>
            simp[APPEND_FRONT_LAST]) >>
         drule_all optimistic_swap_plan_postfix_sim >>
         disch_then (qspec_then `o2pc` strip_assume_tac) >>
         qexists `st'` >> gvs[])
     >> Cases_on `is_halting`
     >- (gvs[] >> qexists `mid` >> simp[execute_plan_def, asm_steps_def]) >>
     qpat_x_assum `if MEM out next_liveness then _ else _` mp_tac >>
     simp[] >> strip_tac >>
     qpat_x_assum `tail = _` SUBST_ALL_TAC >>
     qpat_x_assum `q = _` SUBST_ALL_TAC >>
     `stack_get_depth (Var out) emit.ps_stack = SOME 0` by
       simp[Abbr `emit`, GSYM stack_push_def, stack_get_depth_push] >>
     `popmany_plan [Var out] emit = ([SOPop 1],ps)` by
       simp[Abbr `emit`, initial_fmp_dead_popmany] >>
     drule_all popmany_plan_top_singleton_sim >>
     disch_then (qspec_then `o2pc` mp_tac) >> simp[]) >>
  qexistsl [`1 + LENGTH (execute_plan initial_fmp tail)`, `st`] >>
  conj_tac >- (irule asm_steps_compose_ok >> qexists `mid` >> simp[]) >>
  conj_tac >- (simp[] >> irule venom_asm_rel_release_dead_spills >> gvs[]) >>
  simp[execute_plan_def, exec_stack_op_def, Abbr `push`] >> decide_tac
QED

Theorem bump_emit_input_plan_materialised[local]:
  generated_plan_state_wf spill_base ps /\
  (!op. MEM op [h;h'] /\ is_var_operand op ==>
    (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
    IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  emit_input_plan BUMP [h;h'] nl ps = (iops,ps1) ==>
  pending_inventory_wf [h;h'] ps1 /\
  (!op. LIST_ELEM_COUNT op [h;h'] <=
        LIST_ELEM_COUNT op ps1.ps_stack)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`BUMP`, `h`, `h'`, `nl`, `ps`, `iops`, `ps1`] mp_tac
    emit_input_plan_two_materialised >>
  impl_tac
  >- (conj_tac
      >- (gen_tac >> strip_tac >>
          `(?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
           IS_SOME (FLOOKUP ps.ps_spilled op)` by
            (qpat_assum `!x. MEM x [h; h'] /\ is_var_operand x ==> _`
               (qspec_then `op` mp_tac) >> simp[]) >>
          pop_assum strip_assume_tac
          >- (disj1_tac >> drule stack_get_depth_props >> strip_tac >>
              qpat_x_assum `stack_peek d ps.ps_stack = op`
                (fn th => rewrite_tac[GSYM th]) >>
              rewrite_tac[stack_peek_def] >> match_mp_tac EL_MEM >> decide_tac)
          >> disj2_tac >> Cases_on `FLOOKUP ps.ps_spilled op` >>
             gvs[finite_mapTheory.flookup_thm])
      >> first_assum ACCEPT_TAC)
  >> simp[]
QED

Theorem bump_emit_input_plan_residual_budget_wf[local]:
  generated_plan_state_wf spill_base ps /\
  emit_input_plan BUMP [h;h'] nl ps = (iops,ps1) ==>
  residual_budget_wf spill_base [h;h'] ps1
Proof
  rpt strip_tac >>
  qpat_x_assum `emit_input_plan _ _ _ _ = _` mp_tac >>
  simp[emit_input_plan_two] >>
  rpt (pairarg_tac >> gvs[]) >>
  strip_tac >> gvs[] >>
  `residual_budget_wf spill_base [] ps` by
    (irule residual_budget_wf_canonical >>
     fs[generated_plan_state_wf_def]) >>
  `residual_budget_wf spill_base [h] ps1'` by
    (drule emit_one_input_residual_budget_wf >>
     disch_then drule >> simp[]) >>
  drule emit_one_input_residual_budget_wf >>
  disch_then drule >> simp[]
QED
Theorem bump_reorder_postpop_generated_wf[local]:
  generated_plan_state_wf spill_base ps /\
  emit_input_plan BUMP [h;h'] nl ps = (iops,ps1) /\
  (!op. LIST_ELEM_COUNT op [h;h'] <=
        LIST_ELEM_COUNT op ps1.ps_stack) /\
  2 <= LENGTH ps1.ps_stack /\
  reorder_plan dfg [h;h'] ps1 = (rops,ps4) ==>
  ps4.ps_stack = stack_pop 2 ps4.ps_stack ++ [h;h'] /\
  generated_plan_state_wf spill_base
    (ps4 with ps_stack := stack_pop 2 ps4.ps_stack)
Proof
  rpt strip_tac >>
  `residual_budget_wf spill_base [h;h'] ps1` by
    metis_tac[bump_emit_input_plan_residual_budget_wf] >>
  `plan_state_residual_wf spill_base [h;h'] 2 ps4 /\
   ps4.ps_stack = stack_pop 2 ps4.ps_stack ++ [h;h']` by
    (qspecl_then [`spill_base`, `[h;h']`, `dfg`, `ps1`, `rops`, `ps4`]
       mp_tac reorder_plan_materialised_arranged >> simp[] >>
     metis_tac[]) >>
  mp_tac (Q.SPECL [`spill_base`, `[h;h']`, `ps4`] plan_state_residual_wf_pop) >>
  simp[generated_plan_state_wf_def]
QED
Theorem bump_apply_prefix_ops_ext_relevant[local]:
  !ops lo ps1 ps2.
    ps1.ps_stack = ps2.ps_stack /\
    ps1.ps_spilled = ps2.ps_spilled /\
    ps1.ps_alloc.sa_spill_base = ps2.ps_alloc.sa_spill_base /\
    ps1.ps_alloc.sa_next_offset = ps2.ps_alloc.sa_next_offset ==>
    let via1 = apply_prefix_ops initial_fmp lo ops ps1;
        via2 = apply_prefix_ops initial_fmp lo ops ps2
    in via1.ps_stack = via2.ps_stack /\
       via1.ps_spilled = via2.ps_spilled /\
       via1.ps_alloc.sa_spill_base = via2.ps_alloc.sa_spill_base /\
       via1.ps_alloc.sa_next_offset = via2.ps_alloc.sa_next_offset
Proof
  ACCEPT_TAC reorderSimTheory.apply_prefix_ops_ext_relevant
QED

Theorem bump_prefix_spill_wf_ext_relevant[local]:
  !ops lo ps1 ps2.
    ps1.ps_stack = ps2.ps_stack /\
    ps1.ps_spilled = ps2.ps_spilled /\
    ps1.ps_alloc.sa_spill_base = ps2.ps_alloc.sa_spill_base /\
    ps1.ps_alloc.sa_next_offset = ps2.ps_alloc.sa_next_offset /\
    prefix_spill_wf initial_fmp lo ops ps1 ==>
    prefix_spill_wf initial_fmp lo ops ps2
Proof
  ACCEPT_TAC reorderSimTheory.prefix_spill_wf_ext_relevant
QED

Theorem bump_emit_one_input_next_offset[local]:
  !opc nl op ps ops ps' lo.
    (is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    emit_one_input opc nl op ps = (ops,ps') ==>
    ps'.ps_alloc.sa_next_offset = ps.ps_alloc.sa_next_offset /\
    (apply_prefix_ops initial_fmp lo ops ps).ps_alloc.sa_next_offset =
      ps'.ps_alloc.sa_next_offset
Proof
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `_ /\ _` (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  Cases_on `op`
  >- (qpat_x_assum `emit_one_input _ _ _ _ = _` mp_tac >>
      simp[emit_one_input_def, is_var_operand_def] >> strip_tac >>
      gvs[apply_prefix_ops_def, apply_prefix_op_def, apply_simple_op_def])
  >- (Cases_on `FLOOKUP ps.ps_spilled (Var s)`
      >- (Cases_on `MEM s nl` >>
          gvs[emit_one_input_def, is_var_operand_def, do_dup_def,
              apply_prefix_ops_def, apply_prefix_op_def, apply_simple_op_def])
      >- (Cases_on `MEM s nl` >>
          gvs[emit_one_input_def, is_var_operand_def, do_restore_def,
              free_spill_slot_def, stack_get_depth_def, REVERSE_SNOC,
              stack_find_def, stack_push_def, do_dup_def,
              apply_prefix_ops_append, apply_prefix_ops_def,
              apply_prefix_op_def, apply_simple_op_def]))
  >- (Cases_on `opc = INVOKE` >>
      gvs[emit_one_input_def, is_var_operand_def, apply_prefix_ops_def,
          apply_prefix_op_def, apply_simple_op_def])
QED

Theorem bump_emit_one_input_spilled_shape:
  !opc nl op ps ops ps'.
    emit_one_input opc nl op ps = (ops,ps') ==>
    ps'.ps_spilled = ps.ps_spilled \/
    ps'.ps_spilled = ps.ps_spilled \\ op
Proof
  rpt gen_tac >> Cases_on `op` >>
  simp[emit_one_input_def, is_var_operand_def]
  >- (strip_tac >> gvs[])
  >- (Cases_on `FLOOKUP ps.ps_spilled (Var s)` >> simp[]
      >- (Cases_on `MEM s nl` >> simp[] >>
          Cases_on `stack_get_depth (Var s) ps.ps_stack` >> simp[] >>
          Cases_on `do_dup x ps` >> strip_tac >>
          qspecl_then [`ps`, `x`] mp_tac do_dup_spilled_unchanged >>
          ASM_REWRITE_TAC[] >> strip_tac >> gvs[])
      >- (simp[do_restore_def, stack_get_depth_def, stack_push_def,
               REVERSE_SNOC, stack_find_def] >>
          Cases_on `MEM s nl` >> simp[]
          >- (Cases_on `do_dup 0
                (ps with <|ps_stack := stack_push (Var s) ps.ps_stack;
                  ps_spilled := ps.ps_spilled \\ Var s;
                  ps_alloc := free_spill_slot x ps.ps_alloc|>)` >>
              strip_tac >>
              qspecl_then [`ps with <|ps_stack := stack_push (Var s) ps.ps_stack;
                  ps_spilled := ps.ps_spilled \\ Var s;
                  ps_alloc := free_spill_slot x ps.ps_alloc|>`, `0`]
                mp_tac do_dup_spilled_unchanged >>
              ASM_REWRITE_TAC[stack_push_def] >> strip_tac >>
              gvs[stack_push_def])
          >- (strip_tac >> gvs[])))
  >- (Cases_on `opc = INVOKE` >> simp[] >> strip_tac >> gvs[])
QED

Theorem bump_emit_one_input_bounded_sim[local]:
  !nl op ps ops target lo o2pc prog vs before.
    emit_one_input BUMP nl op ps = (ops,target) /\
    spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
    (!d. is_var_operand op /\ MEM (operand_to_string op) nl /\
         FLOOKUP ps.ps_spilled op = NONE /\
         stack_get_depth op ps.ps_stack = SOME d ==>
         d <= 17 /\ (d = 17 ==> ?xs x. ps.ps_stack = xs ++ [x;x])) /\
    (!l. op = Label l ==> IS_SOME (FLOOKUP lo l)) /\
    prefix_spill_wf initial_fmp lo ops ps /\
    venom_asm_rel lo ps vs before /\
    asm_block_at prog before.as_pc (execute_plan initial_fmp ops) ==>
    ?after.
      asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp ops)) before = AsmOK after /\
      venom_asm_rel lo target vs after /\
      after.as_pc = before.as_pc + LENGTH (execute_plan initial_fmp ops)
Proof
  rpt strip_tac >>
  Cases_on `?d. is_var_operand op /\ MEM (operand_to_string op) nl /\
       FLOOKUP ps.ps_spilled op = NONE /\
       stack_get_depth op ps.ps_stack = SOME d /\ 15 < d`
  >- (pop_assum strip_assume_tac >>
      Cases_on `op` >> gvs[is_var_operand_def, operand_to_string_def] >>
      `do_dup d ps = (ops,target)` by
        (gvs[emit_one_input_def, is_var_operand_def, LET_THM] >>
         Cases_on `do_dup d ps` >> gvs[]) >>
      `d < LENGTH ps.ps_stack` by metis_tac[stack_get_depth_bound] >>
      `d <= 17 /\ (d = 17 ==> ?xs x. ps.ps_stack = xs ++ [x;x])` by
        metis_tac[] >>
      metis_tac[do_dup_two_growth_venom_asm_rel, ADD_COMM]) >>
  `!d. is_var_operand op /\ MEM (operand_to_string op) nl /\
       FLOOKUP ps.ps_spilled op = NONE /\
       stack_get_depth op ps.ps_stack = SOME d ==> d <= 15` by
    (rpt strip_tac >> CCONTR_TAC >> fs[NOT_LESS_EQUAL] >> metis_tac[]) >>
  `(apply_prefix_ops initial_fmp lo ops ps).ps_stack = target.ps_stack /\
   (apply_prefix_ops initial_fmp lo ops ps).ps_spilled = target.ps_spilled /\
   (apply_prefix_ops initial_fmp lo ops ps).ps_alloc.sa_next_offset =
     target.ps_alloc.sa_next_offset` by
    (irule bump_emit_one_input_ss_align_deep_safe >>
     conj_tac >- (qexistsl [`nl`, `op`, `BUMP`] >> simp[]) >> simp[]) >>
  `prefix_wf lo (LENGTH ps.ps_stack) ops` by
    (qspecl_then [`BUMP`, `nl`, `op`, `ps`, `lo`] mp_tac emit_one_input_wf_len >>
     simp[LET_THM] >> metis_tac[]) >>
  `EVERY is_prefix_op ops` by metis_tac[prefix_wf_every_prefix_op] >>
  drule_all mixed_prefix_venom_asm_rel >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  qexists `st'` >> simp[] >>
  irule venom_asm_rel_ps_transfer >>
  qexists `apply_prefix_ops initial_fmp lo ops ps` >> simp[] >>
  metis_tac[apply_prefix_ops_spill_base, emit_one_input_spill_base]
QED

Theorem bump_emit_one_input_bounded_apply_inclusion[local]:
  !nl op ps ops target lo.
    emit_one_input BUMP nl op ps = (ops,target) /\
    spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
    (!d. is_var_operand op /\ MEM (operand_to_string op) nl /\
         FLOOKUP ps.ps_spilled op = NONE /\
         stack_get_depth op ps.ps_stack = SOME d ==>
         d <= 17 /\ (d = 17 ==> ?xs x. ps.ps_stack = xs ++ [x;x])) /\
    prefix_spill_wf initial_fmp lo ops ps ==>
    (apply_prefix_ops initial_fmp lo ops ps).ps_stack = target.ps_stack /\
    (!key off. FLOOKUP (apply_prefix_ops initial_fmp lo ops ps).ps_spilled key = SOME off ==>
       FLOOKUP target.ps_spilled key = SOME off)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `?d. is_var_operand op /\ MEM (operand_to_string op) nl /\
       FLOOKUP ps.ps_spilled op = NONE /\
       stack_get_depth op ps.ps_stack = SOME d /\ 15 < d`
  >- (pop_assum strip_assume_tac >>
      Cases_on `op` >> gvs[is_var_operand_def, operand_to_string_def] >>
      `do_dup d ps = (ops,target)` by
        (gvs[emit_one_input_def, is_var_operand_def, LET_THM] >>
         Cases_on `do_dup d ps` >> gvs[]) >>
      `d < LENGTH ps.ps_stack` by metis_tac[stack_get_depth_bound] >>
      `d <= 17 /\ (d = 17 ==> ?xs x. ps.ps_stack = xs ++ [x;x])` by
        metis_tac[] >>
      drule_all do_dup_two_growth_apply_inclusion >> simp[]) >>
  `!d. is_var_operand op /\ MEM (operand_to_string op) nl /\
       FLOOKUP ps.ps_spilled op = NONE /\
       stack_get_depth op ps.ps_stack = SOME d ==> d <= 15` by
    (rpt strip_tac >> CCONTR_TAC >> fs[NOT_LESS_EQUAL] >> metis_tac[]) >>
  `(apply_prefix_ops initial_fmp lo ops ps).ps_stack = target.ps_stack /\
   (apply_prefix_ops initial_fmp lo ops ps).ps_spilled = target.ps_spilled /\
   (apply_prefix_ops initial_fmp lo ops ps).ps_alloc.sa_next_offset =
     target.ps_alloc.sa_next_offset` by
    (irule bump_emit_one_input_ss_align_deep_safe >>
     conj_tac >- (qexistsl [`nl`, `op`, `BUMP`] >> simp[]) >> simp[]) >>
  simp[]
QED

Theorem bump_second_input_depth_classification[local]:
  !h h' nl ps ops first.
    emit_one_input BUMP nl h ps = (ops,first) /\
    is_var_operand h' /\
    ((?d. stack_get_depth h' ps.ps_stack = SOME d /\ d <= 15) \/
       IS_SOME (FLOOKUP ps.ps_spilled h')) /\
    FLOOKUP first.ps_spilled h' = NONE ==>
    !e. stack_get_depth h' first.ps_stack = SOME e ==>
      e <= 17 /\ (e = 17 ==> ?xs x. first.ps_stack = xs ++ [x;x])
Proof
  rpt gen_tac >> strip_tac
  >- (rpt strip_tac >>
      drule_all emit_one_input_second_depth_bound >> strip_tac >> gvs[] >>
      metis_tac[]) >>
  rpt strip_tac >>
  `first.ps_spilled = ps.ps_spilled \/
   first.ps_spilled = ps.ps_spilled \\ h` by
    metis_tac[bump_emit_one_input_spilled_shape] >>
  `h = h'` by
    (Cases_on `h = h'` >> gvs[finite_mapTheory.DOMSUB_FLOOKUP_THM]) >>
  gvs[] >> drule_all emit_one_input_restored_depth_zero >> simp[]
QED

Theorem bump_emit_input_plan_apply_inclusion[local]:
  !base h h' nl ps input_ops ps1 lo.
    generated_plan_state_wf base ps /\
    (!op. MEM op [h;h'] /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    emit_input_plan BUMP [h;h'] nl ps = (input_ops,ps1) /\
    prefix_spill_wf initial_fmp lo input_ops ps ==>
    (apply_prefix_ops initial_fmp lo input_ops ps).ps_stack = ps1.ps_stack /\
    (apply_prefix_ops initial_fmp lo input_ops ps).ps_alloc.sa_spill_base =
       ps1.ps_alloc.sa_spill_base /\
    (!key off. FLOOKUP (apply_prefix_ops initial_fmp lo input_ops ps).ps_spilled key = SOME off ==>
       FLOOKUP ps1.ps_spilled key = SOME off)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `emit_input_plan _ _ _ _ = _` mp_tac >>
  simp[emit_input_plan_two] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  `prefix_spill_wf initial_fmp lo ops1 ps` by
    (irule prefix_spill_wf_prefix >> qexists `ops2` >> simp[]) >>
  `(apply_prefix_ops initial_fmp lo ops1 ps).ps_stack = ps1'.ps_stack /\
   (apply_prefix_ops initial_fmp lo ops1 ps).ps_spilled = ps1'.ps_spilled` by
    (irule emit_one_input_ss_align_from_spill_wf >>
     conj_tac >- fs[generated_plan_state_wf_def, spill_alloc_layout_wf_def] >>
     conj_tac
     >- (qexistsl [`operand_vars [h'] ++ nl`, `h`, `BUMP`] >>
         ASM_REWRITE_TAC[] >> conj_tac
         >- (rpt strip_tac >>
             qpat_assum `!op. (op = h \/ op = h') /\ is_var_operand op ==> _`
               (qspec_then `Var s` mp_tac) >>
             (impl_tac >- simp[is_var_operand_def]) >>
             strip_tac >- gvs[] >> gvs[]) >> simp[]) >> simp[]) >>
  `(is_var_operand h ==>
    (?d. stack_get_depth h ps.ps_stack = SOME d /\ d <= 15) \/
    IS_SOME (FLOOKUP ps.ps_spilled h))` by
    (strip_tac >>
     qpat_assum `!op. (op = h \/ op = h') /\ is_var_operand op ==> _`
       (qspec_then `h` mp_tac) >> simp[]) >>
  `(apply_prefix_ops initial_fmp lo ops1 ps).ps_alloc.sa_next_offset =
       ps1'.ps_alloc.sa_next_offset` by
    (drule_all bump_emit_one_input_next_offset >> simp[]) >>
  `(apply_prefix_ops initial_fmp lo ops1 ps).ps_alloc.sa_spill_base =
       ps1'.ps_alloc.sa_spill_base` by
    (qpat_assum `emit_one_input _ _ _ ps = _` (mp_tac o MATCH_MP emit_one_input_spill_base) >>
     simp[apply_prefix_ops_spill_base]) >>
  `prefix_spill_wf initial_fmp lo ops2 ps1'` by
    (qspecl_then [`ops2`, `lo`, `apply_prefix_ops initial_fmp lo ops1 ps`, `ps1'`]
       mp_tac bump_prefix_spill_wf_ext_relevant >>
     simp[] >> fs[bump_prefix_spill_wf_append]) >>
  `spill_alloc_layout_wf ps1'.ps_alloc ps1'.ps_spilled` by
    (qspecl_then [`BUMP`, `operand_vars [h'] ++ nl`, `h`, `ps`, `ops1`, `ps1'`]
       mp_tac emit_one_input_layout_wf >>
     simp[] >> fs[generated_plan_state_wf_def]) >>
  `!d. is_var_operand h' /\ MEM (operand_to_string h') nl /\
       FLOOKUP ps1'.ps_spilled h' = NONE /\ stack_get_depth h' ps1'.ps_stack = SOME d ==>
       d <= 17 /\ (d = 17 ==> ?xs x. ps1'.ps_stack = xs ++ [x;x])` by
    (rpt strip_tac >>
     `(?d. stack_get_depth h' ps.ps_stack = SOME d /\ d <= 15) \/
       IS_SOME (FLOOKUP ps.ps_spilled h')` by metis_tac[] >>
     metis_tac[bump_second_input_depth_classification]) >>
  ` (apply_prefix_ops initial_fmp lo ops2 ps1').ps_stack = ps1.ps_stack /\
    (!key off. FLOOKUP (apply_prefix_ops initial_fmp lo ops2 ps1').ps_spilled key = SOME off ==>
       FLOOKUP ps1.ps_spilled key = SOME off)` by
    (drule_all bump_emit_one_input_bounded_apply_inclusion >> simp[]) >>
  qspecl_then [`ops2`, `lo`, `apply_prefix_ops initial_fmp lo ops1 ps`, `ps1'`]
    mp_tac bump_apply_prefix_ops_ext_relevant >>
  simp[LET_THM] >> strip_tac >>
  `ps1.ps_alloc.sa_spill_base = ps1'.ps_alloc.sa_spill_base` by
    (drule emit_one_input_spill_base >> simp[]) >>
  simp[apply_prefix_ops_append, apply_prefix_ops_spill_base] >>
  metis_tac[apply_prefix_ops_spill_base]
QED

Theorem bump_emit_input_plan_venom_asm_rel[local]:
  !base h h' nl ps input_ops ps1 lo o2pc prog vs before.
    generated_plan_state_wf base ps /\
    (!op. MEM op [h;h'] /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. MEM (Label l) [h;h'] ==> IS_SOME (FLOOKUP lo l)) /\
    emit_input_plan BUMP [h;h'] nl ps = (input_ops,ps1) /\
    prefix_spill_wf initial_fmp lo input_ops ps /\
    venom_asm_rel lo ps vs before /\
    asm_block_at prog before.as_pc (execute_plan initial_fmp input_ops) ==>
    ?after.
      asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp input_ops)) before = AsmOK after /\
      venom_asm_rel lo ps1 vs after /\
      after.as_pc = before.as_pc + LENGTH (execute_plan initial_fmp input_ops)
Proof
  rpt strip_tac >>
  qpat_x_assum `emit_input_plan _ _ _ _ = _` mp_tac >>
  simp[emit_input_plan_two] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  `prefix_spill_wf initial_fmp lo ops1 ps` by
    (irule prefix_spill_wf_prefix >> qexists `ops2` >> simp[]) >>
  `(apply_prefix_ops initial_fmp lo ops1 ps).ps_stack = ps1'.ps_stack /\
   (apply_prefix_ops initial_fmp lo ops1 ps).ps_spilled = ps1'.ps_spilled` by
    (irule emit_one_input_ss_align_from_spill_wf >>
     conj_tac
     >- fs[generated_plan_state_wf_def, spill_alloc_layout_wf_def] >>
     conj_tac
     >- (qexistsl [`operand_vars [h'] ++ nl`, `h`, `BUMP`] >>
         ASM_REWRITE_TAC[] >>
         conj_tac
         >- (rpt strip_tac >>
             qpat_assum `!op. (op = h \/ op = h') /\ is_var_operand op ==> _`
               (qspec_then `Var s` mp_tac) >>
             (impl_tac >- simp[is_var_operand_def]) >>
             strip_tac >- gvs[] >> gvs[]) >>
         simp[]) >>
     ASM_REWRITE_TAC[]) >>
  `(is_var_operand h ==>
    (?d. stack_get_depth h ps.ps_stack = SOME d /\ d <= 15) \/
    IS_SOME (FLOOKUP ps.ps_spilled h))` by
    (strip_tac >>
     qpat_assum `!op. (op = h \/ op = h') /\ is_var_operand op ==> _`
       (qspec_then `h` mp_tac) >> simp[]) >>
  `(apply_prefix_ops initial_fmp lo ops1 ps).ps_alloc.sa_spill_base =
     ps1'.ps_alloc.sa_spill_base` by
    (qspecl_then [`BUMP`, `operand_vars [h'] ++ nl`, `h`, `ps`,
       `ops1`, `ps1'`] mp_tac emit_one_input_spill_base >>
     ASM_REWRITE_TAC[] >> strip_tac >>
     simp[apply_prefix_ops_spill_base] >> metis_tac[]) >>
  `(apply_prefix_ops initial_fmp lo ops1 ps).ps_alloc.sa_next_offset =
     ps1'.ps_alloc.sa_next_offset` by
    (drule_all bump_emit_one_input_next_offset >> simp[]) >>
  `prefix_spill_wf initial_fmp lo ops2
     (apply_prefix_ops initial_fmp lo ops1 ps)` by
    fs[bump_prefix_spill_wf_append] >>
  `prefix_spill_wf initial_fmp lo ops2 ps1'` by
    (qspecl_then [`ops2`, `lo`,
       `apply_prefix_ops initial_fmp lo ops1 ps`, `ps1'`]
       mp_tac bump_prefix_spill_wf_ext_relevant >>
     (impl_tac >- (rpt conj_tac >> simp[])) >> simp[]) >>
  `spill_alloc_layout_wf ps1'.ps_alloc ps1'.ps_spilled` by
    (qspecl_then [`BUMP`, `operand_vars [h'] ++ nl`, `h`, `ps`,
       `ops1`, `ps1'`] mp_tac emit_one_input_layout_wf >>
     ASM_REWRITE_TAC[] >> fs[generated_plan_state_wf_def]) >>
  `asm_block_at prog before.as_pc (execute_plan initial_fmp ops1) /\
   asm_block_at prog (before.as_pc + LENGTH (execute_plan initial_fmp ops1))
      (execute_plan initial_fmp ops2)` by
    gvs[execute_plan_append, asm_block_at_append] >>
  `prefix_wf lo (LENGTH ps.ps_stack) ops1` by
    (qspecl_then [`BUMP`, `operand_vars [h'] ++ nl`, `h`, `ps`, `lo`]
       mp_tac emit_one_input_wf_len >> simp[LET_THM] >> metis_tac[]) >>
  `EVERY is_prefix_op ops1` by metis_tac[prefix_wf_every_prefix_op] >>
  drule_all mixed_prefix_venom_asm_rel >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  `venom_asm_rel lo ps1' vs st'` by
    (irule venom_asm_rel_ps_transfer >>
     qexists `apply_prefix_ops initial_fmp lo ops1 ps` >> simp[]) >>
  `!d. is_var_operand h' /\ MEM (operand_to_string h') nl /\
       FLOOKUP ps1'.ps_spilled h' = NONE /\
       stack_get_depth h' ps1'.ps_stack = SOME d ==>
       d <= 17 /\ (d = 17 ==> ?xs x. ps1'.ps_stack = xs ++ [x;x])` by
    (rpt strip_tac >>
     `(?d. stack_get_depth h' ps.ps_stack = SOME d /\ d <= 15) \/
       IS_SOME (FLOOKUP ps.ps_spilled h')` by metis_tac[] >>
     metis_tac[bump_second_input_depth_classification]) >>
  `asm_block_at prog st'.as_pc (execute_plan initial_fmp ops2)` by metis_tac[] >>
  qspecl_then [`nl`, `h'`, `ps1'`, `ops2`, `ps1`, `lo`, `o2pc`,
               `prog`, `vs`, `st'`] mp_tac bump_emit_one_input_bounded_sim >>
  (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac >>
  qexists `after` >>
  gvs[execute_plan_append, LENGTH_APPEND, asm_steps_add]
QED
Theorem bump_asm_block_at_after_two_prefixes:
  !prog pc initial_fmp ops1 ops2 suffix.
    asm_block_at prog pc
      (execute_plan initial_fmp (ops1 ++ ops2 ++ suffix)) ==>
    asm_block_at prog
      (pc + LENGTH (execute_plan initial_fmp (ops1 ++ ops2)))
      (execute_plan initial_fmp suffix)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `asm_block_at _ _ _` mp_tac >>
  PURE_REWRITE_TAC[execute_plan_append, asm_block_at_append] >>
  strip_tac >> fs[LENGTH_APPEND, arithmeticTheory.ADD_ASSOC]
QED

Theorem bump_input_reorder_venom_asm_rel[local]:
  !base h h' nl ps input_ops ps1 dfg reorder_ops ps4
   initial_fmp lo o2pc prog vs as.
    generated_plan_state_wf base ps /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker) [h;h'] /\
    (!op. MEM op [h;h'] /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. MEM (Label l) [h;h'] ==> IS_SOME (FLOOKUP lo l)) /\
    (!op at. MEM op [h;h'] /\
       (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at [h;h']) /\
       operand_equiv dfg op at ==>
       operand_val vs lo op = operand_val vs lo at) /\
    emit_input_plan BUMP [h;h'] nl ps = (input_ops,ps1) /\
    2 <= LENGTH ps1.ps_stack /\
    reorder_plan dfg [h;h'] ps1 = (reorder_ops,ps4) /\
    prefix_spill_wf initial_fmp lo (input_ops ++ reorder_ops) ps /\
    venom_asm_rel lo ps vs as /\
    asm_block_at prog as.as_pc
      (execute_plan initial_fmp (input_ops ++ reorder_ops)) ==>
    ?as'.
      asm_steps lo o2pc prog
        (LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops))) as =
        AsmOK as' /\
      venom_asm_rel lo ps4 vs as' /\
      as'.as_pc = as.as_pc +
        LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops))
Proof
  rpt strip_tac >>
  `prefix_spill_wf initial_fmp lo input_ops ps` by
    (irule prefix_spill_wf_prefix >> qexists `reorder_ops` >> simp[]) >>
  `asm_block_at prog as.as_pc (execute_plan initial_fmp input_ops)` by
    (qpat_x_assum `asm_block_at _ _ (execute_plan _ (_ ++ _))` mp_tac >>
     simp[execute_plan_append, asm_block_at_append]) >>
  drule_all bump_emit_input_plan_venom_asm_rel >>
  disch_then (qspecl_then [`o2pc`] strip_assume_tac) >>
  rename1 `venom_asm_rel lo ps1 vs st'` >>
  `(apply_prefix_ops initial_fmp lo input_ops ps).ps_stack = ps1.ps_stack /\
   (apply_prefix_ops initial_fmp lo input_ops ps).ps_alloc.sa_spill_base =
     ps1.ps_alloc.sa_spill_base /\
   (!key off. FLOOKUP (apply_prefix_ops initial_fmp lo input_ops ps).ps_spilled key = SOME off ==>
       FLOOKUP ps1.ps_spilled key = SOME off)` by
    (drule_all bump_emit_input_plan_apply_inclusion >> simp[]) >>
  `exact_two_planner_ready base' h h' ps1` by
    (qspecl_then [`base'`, `BUMP`, `h`, `h'`, `nl`, `ps`, `input_ops`, `ps1`]
       mp_tac emit_input_plan_two_exact_two_planner_ready >>
     ASM_REWRITE_TAC[] >>
     (impl_tac >-
       (conj_tac >- metis_tac[generated_plan_state_wf_residual_nil] >>
        rpt strip_tac >>
        qpat_assum `!op. MEM op [h;h'] /\ is_var_operand op ==> _`
          (qspec_then `op` mp_tac) >>
        (impl_tac >- simp[]) >> strip_tac
        >- (disj1_tac >> drule stack_get_depth_props >> strip_tac >>
            fs[stack_peek_def, MEM_EL] >>
            qexists `LENGTH ps.ps_stack - (d + 1)` >>
            conj_tac >- decide_tac >> simp[])
        >- (disj2_tac >> Cases_on `FLOOKUP ps.ps_spilled op` >>
            gvs[finite_mapTheory.flookup_thm]))) >>
     simp[]) >>
  `prefix_spill_wf initial_fmp lo reorder_ops ps1` by
    (`prefix_spill_wf initial_fmp lo reorder_ops
        (apply_prefix_ops initial_fmp lo input_ops ps)` by
       fs[bump_prefix_spill_wf_append] >>
     `EVERY (spill_fresh_for ps1.ps_spilled) reorder_ops` by
       (drule_all reorder_plan_exact_two_spills_fresh >> simp[]) >>
     `spill_alloc_layout_wf ps1.ps_alloc ps1.ps_spilled` by
       fs[exact_two_planner_ready_def, residual_budget_wf_def] >>
     irule prefix_spill_wf_replay_extension >>
     conj_tac >- metis_tac[spill_alloc_layout_wf_spilled_separated] >>
     simp[] >> qexists `apply_prefix_ops initial_fmp lo input_ops ps` >> simp[]) >>
  `asm_block_at prog st'.as_pc (execute_plan initial_fmp reorder_ops)` by
    (qpat_x_assum `asm_block_at prog as.as_pc
       (execute_plan initial_fmp (input_ops ++ reorder_ops))` mp_tac >>
     simp[execute_plan_append, asm_block_at_append] >> metis_tac[]) >>
  `!op at. MEM op [h;h'] /\
    (MEM at ps1.ps_stack \/ at IN FDOM ps1.ps_spilled) /\
    operand_equiv dfg op at ==>
    operand_val vs lo op = operand_val vs lo at` by
    (drule_at (Pat `emit_input_plan _ _ _ _ = _`)
       emit_input_plan_inventory_subset >> metis_tac[]) >>
  qspecl_then [`base'`, `dfg`, `h`, `h'`, `ps1`, `reorder_ops`, `ps4`,
    `lo`, `o2pc`, `prog`, `vs`, `st'`] mp_tac
    reorder_plan_exact_two_venom_asm_rel >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qexists `st''` >>
  ASM_REWRITE_TAC[execute_plan_append, LENGTH_APPEND, asm_steps_add] >>
  simp[]
QED

Theorem bump_emit_sim_sem_stack:
  !lo o2pc prog initial_fmp psA psB vs as stk base_op size_op
   ptr_out next_out base_val sz.
    venom_asm_rel lo psA vs as /\
    plan_stack_sem_eq lo vs psA.ps_stack psB.ps_stack /\
    psB.ps_spilled = psA.ps_spilled /\
    psB.ps_alloc.sa_spill_base = psA.ps_alloc.sa_spill_base /\
    psB.ps_alloc.sa_next_offset = psA.ps_alloc.sa_next_offset /\
    psB.ps_stack = stk ++ [base_op; size_op] /\
    base_op <> dead_stack_marker /\ size_op <> dead_stack_marker /\
    operand_val vs lo base_op = SOME base_val /\
    operand_val vs lo size_op = SOME sz /\
    ptr_out <> next_out /\
    EVERY (\op. case op of Var x => x <> ptr_out /\ x <> next_out | _ => T)
      psB.ps_stack /\
    (!op. op IN FDOM psB.ps_spilled ==>
       case op of Var x => x <> ptr_out /\ x <> next_out | _ => T) /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp bump_emit_ops) ==>
    ?as'.
      asm_steps lo o2pc prog 2 as = AsmOK as' /\
      venom_asm_rel lo
        (psB with ps_stack :=
           stack_push (Var next_out)
             (stack_push (Var ptr_out) (stack_pop 2 psB.ps_stack)))
        (update_var next_out (base_val + sz)
          (update_var ptr_out base_val vs)) as' /\
      as'.as_pc = as.as_pc + 2
Proof
  rpt strip_tac >>
  `venom_asm_rel lo psB vs as` by
    (qspecl_then [`lo`, `psA`, `psB`, `vs`, `as`] mp_tac
       venom_asm_rel_sem_stack_transport >> simp[]) >>
  qspecl_then [`lo`, `o2pc`, `prog`, `initial_fmp`, `psB`, `vs`, `as`,
    `stk`, `base_op`, `size_op`, `ptr_out`, `next_out`, `base_val`, `sz`]
    mp_tac bump_emit_sim >> simp[]
QED

Theorem bump_step_no_halt_abort:
  inst.inst_opcode = BUMP ==>
  step_inst fuel ctx inst s <> Halt s' /\
  step_inst fuel ctx inst s <> Abort a s'
Proof
  strip_tac >> simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  rpt strip_tac >> gvs[AllCaseEqs()]
QED

(* Independent BUMP specialization: no dependency on admitted non-BUMP cases.
   The unused concrete-map equalities of gen_inst_ok_sim are omitted, so this
   boundary also applies to arbitrary mutually consistent operand maps. *)
Theorem gen_inst_bump_ok_sim:
  !fuel ctx lo o2pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label base ps vs as ops ps'.
    inst.inst_opcode = BUMP /\
    inst.inst_opcode <> INVOKE /\
    generated_plan_state_wf base ps /\ codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\ inst_wf inst /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs lo op) /\
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val vs lo op = operand_val vs lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T)
                inst.inst_outputs) /\
    (!dist prev val_op.
       inst.inst_opcode = PHI /\
       stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
         ps.ps_stack = SOME dist /\ vs.vs_prev_bb = SOME prev /\
       resolve_phi prev inst.inst_operands = SOME val_op ==>
       operand_val vs lo (stack_peek dist ps.ps_stack) = eval_operand val_op vs) /\
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs as /\ n2w initial_fmp = vs.vs_initial_fmp /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps = SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' /\
          inst_memory_safe ps'.ps_alloc inst vs vs' ==>
      ?n as'.
        asm_steps lo o2pc prog n as = AsmOK as' /\
        venom_asm_rel lo ps' vs' as' /\
        (~is_terminator inst.inst_opcode ==>
         as'.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp ops))
Proof
  rpt strip_tac >>
  `plan_slots_bounded base' ps` by fs[generated_plan_state_wf_def] >>
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[Once generate_inst_plan_def, is_param_opcode_def] >> strip_tac >>
  gvs[is_param_opcode_def] >> suspend "bump"
QED

Resume gen_inst_bump_ok_sim[bump]:
  qpat_x_assum `inst_wf inst` mp_tac >>
  simp[inst_wf_def] >> strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_def] >>
  qpat_x_assum `generate_regular_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_regular_inst_plan_def, compute_operands_def,
       is_commutative_def, generate_emit_ops_def,
       bump_emit_ops_def] >>
  Cases_on `inst.inst_operands` >> gvs[] >> Cases_on `t` >> gvs[] >>
  Cases_on `inst.inst_outputs` >> gvs[] >> Cases_on `t` >> gvs[] >>
  rpt strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  `compute_operands inst = [h;h']` by
    simp[compute_operands_def, python_stack_operands_def,
         ir_specific_operand_order_def] >>
  fs[python_stack_operands_def, ir_specific_operand_order_def] >>
  `(is_var_operand h ==>
      (?d. stack_get_depth h ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled h)) /\
   (is_var_operand h' ==>
      (?d. stack_get_depth h' ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled h'))` by
    (conj_tac
     >- (qpat_assum `!op. (op = h \/ op = h') /\ is_var_operand op ==> _`
           (qspec_then `h` mp_tac) >> simp[])
     >> qpat_assum `!op. (op = h \/ op = h') /\ is_var_operand op ==> _`
          (qspec_then `h'` mp_tac) >> simp[]) >>
  `prefix_wf lo (LENGTH ps.ps_stack) input_ops /\
   prefix_end_len lo (LENGTH ps.ps_stack) input_ops = LENGTH ps1.ps_stack /\
   prefix_wf lo (LENGTH ps1.ps_stack) reorder_ops /\
   prefix_end_len lo (LENGTH ps1.ps_stack) reorder_ops = LENGTH ps4.ps_stack` by
    (qspecl_then [`[h;h']`, `BUMP`, `next_liveness`, `ps`, `lo`]
       mp_tac emit_input_plan_wf_len >>
     (impl_tac >- simp[]) >>
     (impl_tac >- (rpt strip_tac >>
       qpat_assum `!l. Label l = h \/ Label l = h' ==> _`
         (qspec_then `l` match_mp_tac) >>
       gvs[])) >> strip_tac >>
     qspecl_then [`dfg`, `[h;h']`, `ps1`, `lo`] mp_tac
       (CONV_RULE (DEPTH_CONV pairLib.GEN_BETA_CONV)
          (REWRITE_RULE [LET_THM] reorder_plan_wf_len)) >>
     (impl_tac >- gvs[]) >> gvs[]) >>
  `prefix_wf lo (LENGTH ps.ps_stack) (input_ops ++ reorder_ops)` by
    (irule prefix_wf_append >> gvs[]) >>
  `EVERY is_prefix_op (input_ops ++ reorder_ops)` by
    metis_tac[prefix_wf_every_prefix_op] >>
  `!op. MEM op [h;h'] /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)` by
    (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `!l. MEM (Label l) [h;h'] ==> IS_SOME (FLOOKUP lo l)` by
    (rpt strip_tac >>
     qpat_assum `!l. Label l = h \/ Label l = h' ==> _`
       (qspec_then `l` match_mp_tac) >>
     gvs[]) >>
  `2 <= LENGTH ps1.ps_stack` by first_assum ACCEPT_TAC >>
  `prefix_spill_wf initial_fmp lo (input_ops ++ reorder_ops) ps` by
    (qspecl_then [`input_ops ++ reorder_ops`,
       `[SODup 2; SOEmit "ADD"] ++
        pop_ops ++ opt_ops`, `lo`, `ps`] mp_tac
       prefix_spill_wf_front_prefix >>
     simp[APPEND_ASSOC]) >>
  `asm_block_at prog as.as_pc
     (execute_plan initial_fmp (input_ops ++ reorder_ops))` by
    (qpat_x_assum `asm_block_at prog as.as_pc
       (execute_plan initial_fmp _)` mp_tac >>
     simp[APPEND_ASSOC, execute_plan_append, asm_block_at_append]) >>
  qspecl_then [`base'`, `h`, `h'`, `next_liveness`, `ps`, `input_ops`,
    `ps1`, `dfg`, `reorder_ops`, `ps4`, `initial_fmp`, `lo`, `o2pc`,
    `prog`, `vs`, `as`] mp_tac bump_input_reorder_venom_asm_rel >>
  (impl_tac >- (simp[] >> ASM_REWRITE_TAC[] >> metis_tac[])) >>
  strip_tac >>
  qpat_x_assum `(case eval_operand h vs of _ => _) = OK vs'` mp_tac >>
  Cases_on `eval_operand h vs` >> gvs[] >>
  Cases_on `eval_operand h' vs` >> gvs[] >>
  `!op. LIST_ELEM_COUNT op [h;h'] <=
        LIST_ELEM_COUNT op ps1.ps_stack` by
    (irule (cj 2 bump_emit_input_plan_materialised) >>
     qexistsl [`input_ops`, `next_liveness`, `ps`, `base'`] >> simp[] >>
     first_assum ACCEPT_TAC) >>
  `ps4.ps_stack = stack_pop 2 ps4.ps_stack ++ [h;h'] /\
   generated_plan_state_wf base'
     (ps4 with ps_stack := stack_pop 2 ps4.ps_stack)` by
    metis_tac[bump_reorder_postpop_generated_wf] >>
  `h'' <> h'³'` by
    metis_tac[codegen_ready_bump_outputs_distinct] >>
  `~MEM (Var h'') ps.ps_stack /\
   Var h'' NOTIN FDOM ps.ps_spilled` by
    (conj_tac
     >- (strip_tac >>
         qpat_assum `EVERY _ ps.ps_stack`
           (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         disch_then (qspec_then `Var h''` mp_tac) >> simp[])
     >> strip_tac >>
        qpat_assum `!op. op IN FDOM ps.ps_spilled ==> _`
          (qspec_then `Var h''` mp_tac) >> simp[]) >>
  `~MEM (Var h'³') ps.ps_stack /\
   Var h'³' NOTIN FDOM ps.ps_spilled` by
    (conj_tac
     >- (strip_tac >>
         qpat_assum `EVERY _ ps.ps_stack`
           (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         disch_then (qspec_then `Var h'³'` mp_tac) >> simp[])
     >> strip_tac >>
        qpat_assum `!op. op IN FDOM ps.ps_spilled ==> _`
          (qspec_then `Var h'³'` mp_tac) >> simp[]) >>
  `~MEM (Var h'') ps1.ps_stack /\
   Var h'' NOTIN FDOM ps1.ps_spilled` by
    (qspecl_then [`BUMP`, `[h;h']`, `next_liveness`, `ps`,
       `input_ops`, `ps1`, `h''`] mp_tac emit_input_plan_preserves_not_mem >>
     simp[]) >>
  `~MEM (Var h'³') ps1.ps_stack /\
   Var h'³' NOTIN FDOM ps1.ps_spilled` by
    (qspecl_then [`BUMP`, `[h;h']`, `next_liveness`, `ps`,
       `input_ops`, `ps1`, `h'³'`] mp_tac emit_input_plan_preserves_not_mem >>
     simp[]) >>
  `~MEM (Var h'') ps4.ps_stack /\
   Var h'' NOTIN FDOM ps4.ps_spilled` by
    (qspecl_then [`dfg`, `[h;h']`, `ps1`, `reorder_ops`, `ps4`, `h''`]
       mp_tac reorder_plan_preserves_not_mem_reachable >> simp[]) >>
  `~MEM (Var h'³') ps4.ps_stack /\
   Var h'³' NOTIN FDOM ps4.ps_spilled` by
    (qspecl_then [`dfg`, `[h;h']`, `ps1`, `reorder_ops`, `ps4`, `h'³'`]
       mp_tac reorder_plan_preserves_not_mem_reachable >> simp[]) >>
  `generated_plan_state_wf base'
     (ps4 with ps_stack :=
       stack_push (Var h'³')
         (stack_push (Var h'') (stack_pop 2 ps4.ps_stack)))` by
    (irule generated_plan_state_wf_bump_outputs >> simp[]) >>
  `operand_val vs lo h = SOME x` by metis_tac[] >>
  `operand_val vs lo h' = SOME x'` by metis_tac[] >>
  `asm_block_at prog
     (as.as_pc + LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops)))
     (execute_plan initial_fmp (bump_emit_ops ++ pop_ops ++ opt_ops))` by
    (qspecl_then [`prog`, `as.as_pc`, `initial_fmp`, `input_ops`,
       `reorder_ops`, `bump_emit_ops ++ pop_ops ++ opt_ops`] mp_tac
       bump_asm_block_at_after_two_prefixes >>
     simp[bump_emit_ops_def] >> ASM_REWRITE_TAC[]) >>
  `as'.as_pc =
     as.as_pc + LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops))` by
    decide_tac >>
  `asm_block_at prog as'.as_pc
     (execute_plan initial_fmp (bump_emit_ops ++ pop_ops ++ opt_ops))` by
    (qpat_x_assum `asm_block_at prog (as.as_pc + _) _` mp_tac >>
     qpat_assum `as'.as_pc = as.as_pc + _`
       (fn th => rewrite_tac[GSYM th])) >>
  qpat_x_assum `asm_block_at prog as'.as_pc
     (execute_plan initial_fmp (bump_emit_ops ++ pop_ops ++ opt_ops))`
    mp_tac >>
  PURE_REWRITE_TAC[execute_plan_append, asm_block_at_append] >> strip_tac >>
  `EVERY (\op. case op of Var v => v <> h'' /\ v <> h'³' | _ => T)
     ps4.ps_stack` by
    (simp[EVERY_MEM] >> rpt strip_tac >> Cases_on `op` >> gvs[] >>
     metis_tac[]) >>
  `!op. op IN FDOM ps4.ps_spilled ==>
     (case op of Var v => v <> h'' /\ v <> h'³' | _ => T)` by
    (rpt strip_tac >> Cases_on `op` >> gvs[] >> metis_tac[]) >>
  `asm_block_at prog as'.as_pc
     (execute_plan initial_fmp bump_emit_ops)` by
    (qpat_assum `asm_block_at prog as'.as_pc _` mp_tac >>
     simp[bump_emit_ops_def]) >>
  qspecl_then [`lo`, `o2pc`, `prog`, `initial_fmp`, `ps4`, `ps4`, `vs`,
    `as'`, `stack_pop 2 ps4.ps_stack`, `h`, `h'`, `h''`, `h'³'`, `x`, `x'`]
    mp_tac bump_emit_sim_sem_stack >>
  (impl_tac >-
    (rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC, simp[plan_stack_sem_eq_def]])) >>
  strip_tac >>
  `LENGTH (execute_plan initial_fmp bump_emit_ops) = 2` by
    simp[bump_emit_ops_def, execute_plan_def, exec_stack_op_def] >>
  `as''.as_pc =
     as'.as_pc + LENGTH (execute_plan initial_fmp bump_emit_ops)` by
    (qpat_assum `as''.as_pc = as'.as_pc + 2` mp_tac >>
     ASM_REWRITE_TAC[]) >>
  `asm_block_at prog as''.as_pc
     (execute_plan initial_fmp pop_ops)` by
    (qpat_x_assum `asm_block_at prog
       (as'.as_pc + LENGTH (execute_plan initial_fmp bump_emit_ops))
       (execute_plan initial_fmp pop_ops)` mp_tac >>
     qpat_assum `as''.as_pc = as'.as_pc + _`
       (fn th => rewrite_tac[GSYM th])) >>
  `?npop as8.
     asm_steps lo o2pc prog npop as'' = AsmOK as8 /\
     venom_asm_rel lo ps8
       (update_var h'³' (x + x')
         (update_var h'' x vs)) as8 /\
     as8.as_pc = as''.as_pc + LENGTH (execute_plan initial_fmp pop_ops)` by
    (qspecl_then
          [`~MEM h'' next_liveness`, `~MEM h'³' next_liveness`,
           `Var h''`, `Var h'³'`, `stack_pop 2 ps4.ps_stack`,
           `ps4 with ps_stack :=
              stack_push (Var h'³')
                (stack_push (Var h'') (stack_pop 2 ps4.ps_stack))`,
           `pop_ops`, `ps8`, `lo`, `o2pc`, `prog`,
           `update_var h'³' (x + x')
              (update_var h'' x vs)`, `as''`]
          mp_tac popmany_plan_top_two_sim >>
        (impl_tac >-
          ((conj_tac >- simp[stack_push_def]) >>
           (conj_tac >- simp[]) >>
           (conj_tac >-
             (qpat_x_assum `popmany_plan _ _ = (pop_ops,ps8)` mp_tac >>
              Cases_on `MEM h'' next_liveness` >>
              Cases_on `MEM h'³' next_liveness` >> simp[])) >>
           (conj_tac >- first_assum ACCEPT_TAC) >>
           first_assum ACCEPT_TAC)) >>
        simp[]) >>
  `generated_plan_state_wf base' ps8` by
    (qspecl_then
          [`base'`, `~MEM h'' next_liveness`, `~MEM h'³' next_liveness`,
           `Var h''`, `Var h'³'`, `stack_pop 2 ps4.ps_stack`,
           `ps4 with ps_stack :=
              stack_push (Var h'³')
                (stack_push (Var h'') (stack_pop 2 ps4.ps_stack))`,
           `pop_ops`, `ps8`] mp_tac popmany_plan_top_two_generated_wf >>
        (impl_tac >-
          ((conj_tac >- first_assum ACCEPT_TAC) >>
           (conj_tac >- simp[stack_push_def]) >>
           (conj_tac >- simp[]) >>
           (qpat_x_assum `popmany_plan _ _ = (pop_ops,ps8)` mp_tac >>
            Cases_on `MEM h'' next_liveness` >>
            Cases_on `MEM h'³' next_liveness` >> simp[]))) >>
        simp[]) >>
  `asm_block_at prog as8.as_pc (execute_plan initial_fmp opt_ops)` by
    (qpat_x_assum `asm_block_at prog _
       (execute_plan initial_fmp opt_ops)` mp_tac >>
     qpat_assum `as8.as_pc = as''.as_pc + _` mp_tac >>
     qpat_assum `as''.as_pc = as'.as_pc + _` mp_tac >>
     simp[]) >>
  strip_tac >> gvs[] >>
  qabbrev_tac `pre_ops = input_ops ++ reorder_ops ++ bump_emit_ops ++ pop_ops` >>
  Cases_on `opt_ops`
  >- (Cases_on `(if MEM h'' next_liveness then
                   h''::if MEM h'³' next_liveness then [h'³'] else []
                 else if MEM h'³' next_liveness then [h'³'] else []) = []`
      >- (qpat_x_assum `(if _ = [] then _ else _) = ([],ps9)` mp_tac >>
          ASM_REWRITE_TAC[] >> strip_tac >> gvs[] >>
          `venom_asm_rel lo (release_dead_spills next_liveness ps8)
             (update_var h'³' (x + x')
               (update_var h'' x vs)) as8` by
            (irule venom_asm_rel_release_dead_spills >> ASM_REWRITE_TAC[]) >>
          qexistsl [`LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops)) +
                     (2 + npop)`, `as8`] >>
          gvs[asm_steps_add, execute_plan_append, LENGTH_APPEND] >>
          simp[execute_plan_def, exec_stack_op_def] >> decide_tac) >>
      qpat_x_assum `(if _ = [] then _ else _) = ([],ps9)` mp_tac >>
      ASM_REWRITE_TAC[] >> strip_tac >>
      `prefix_spill_wf initial_fmp lo (FRONT ([]:stack_op list)) ps` by
        simp[prefix_spill_wf_def] >>
      drule optimistic_swap_plan_postfix_sim_cross_view >>
      disch_then drule >> disch_then drule >> disch_then drule >>
      disch_then (qspecl_then [`o2pc`, `prog`] mp_tac) >>
      (impl_tac >-
        (qpat_assum `asm_block_at prog _ (execute_plan initial_fmp [])` mp_tac >>
         ASM_REWRITE_TAC[])) >> strip_tac >>
      `venom_asm_rel lo (release_dead_spills next_liveness ps9)
         (update_var h'³' (x + x')
           (update_var h'' x vs)) st'` by
        (irule venom_asm_rel_release_dead_spills >> ASM_REWRITE_TAC[]) >>
      qexistsl [`LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops)) +
                 (2 + (npop + LENGTH (execute_plan initial_fmp ([]:stack_op list))))`,
                 `st'`] >>
      gvs[asm_steps_add, execute_plan_append, LENGTH_APPEND] >>
      simp[execute_plan_def, exec_stack_op_def] >> decide_tac) >>
  `prefix_spill_wf initial_fmp lo (FRONT (h'⁴'::t))
     (apply_prefix_ops initial_fmp lo pre_ops ps)` by
    (qpat_x_assum `prefix_spill_wf initial_fmp lo (FRONT _) ps` mp_tac >>
     simp[Abbr `pre_ops`, APPEND_ASSOC, FRONT_APPEND_NOT_NIL,
          bump_prefix_spill_wf_append] >> strip_tac >>
     ASM_REWRITE_TAC[bump_emit_ops_def]) >>
  qpat_x_assum `(if _ = [] then _ else _) = (h'⁴'::t,ps9)` mp_tac >>
  Cases_on `(if MEM h'' next_liveness then
               h''::if MEM h'³' next_liveness then [h'³'] else []
             else if MEM h'³' next_liveness then [h'³'] else []) = []` >>
  gvs[] >> strip_tac >>
  drule optimistic_swap_plan_postfix_sim_cross_view >>
  disch_then drule >> disch_then drule >> disch_then drule >>
  disch_then (qspecl_then [`o2pc`, `prog`] mp_tac) >>
  (impl_tac >-
    (qpat_assum `asm_block_at prog _ (execute_plan initial_fmp (h'⁴'::t))`
       mp_tac >> ASM_REWRITE_TAC[])) >> strip_tac >>
  `venom_asm_rel lo (release_dead_spills next_liveness ps9)
     (update_var h'³' (x + x')
       (update_var h'' x vs)) st'` by
    (irule venom_asm_rel_release_dead_spills >> ASM_REWRITE_TAC[]) >>
  qexistsl [`LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops)) +
             (2 + (npop + LENGTH (execute_plan initial_fmp (h'⁴'::t))))`,
             `st'`] >>
  gvs[asm_steps_add, execute_plan_append, LENGTH_APPEND] >>
  simp[execute_plan_def, exec_stack_op_def] >> decide_tac

QED
Finalise gen_inst_bump_ok_sim

Resume gen_inst_ok_sim_reloc[bump]:
  drule gen_inst_bump_ok_sim >>
  simp[Once generate_inst_plan_def, is_param_opcode_def] >>
  disch_then irule >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >>
  qexistsl_tac [`base'`, `ctx`, `fuel`, `vs`] >> simp[] >> metis_tac[]
QED

Resume gen_inst_ok_sim_reloc[none]:
  (* Opcodes with an EVM name contradict the NONE case; drop them with a
     goal-only rewrite before the full gvs, which is slow on 100+ goals. *)
  qpat_x_assum `venom_to_evm_name _ = NONE` mp_tac >>
  Cases_on `inst.inst_opcode` >>
  simp_tac (srw_ss()) [venom_to_evm_name_def] >>
  gvs[venom_to_evm_name_def, is_pre_codegen_opcode_def,
      is_unlowered_fmp_opcode_def,
      is_unlowered_internal_call_opcode_def,
      is_raw_fmp_opcode_def, is_fmp_param_opcode_def]
  >> TRY (`inst.inst_opcode <> ISTORE /\
           inst.inst_opcode <> JMP /\
           inst.inst_opcode <> JNZ /\
           inst.inst_opcode <> DJMP /\
           inst.inst_opcode <> ASSIGN /\
           inst.inst_opcode <> LOG /\
           inst.inst_opcode <> ASSERT /\
           inst.inst_opcode <> ASSERT_UNREACHABLE` by simp[] >>
          qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
          simp[step_inst_non_invoke, Once step_inst_base_def] >>
          every_case_tac >> simp[] >> NO_TAC)
  >> suspend "istore"
QED

(* Saved concrete baseline check: includes every assembly record field. *)
Theorem istore_emit_relation_agreement:
  let inst = mk_inst 0 ISTORE [Lit (0w:bytes32); Lit (1w:bytes32)] [] in
  let vs = init_venom_state "entry" in
  let ps = (init_plan_state 0) with
             ps_stack := [Lit (0w:bytes32); Lit (1w:bytes32)] in
  let st = <| as_stack := [(1w:bytes32); (0w:bytes32)];
              as_memory := [];
              as_accounts := vs.vs_accounts;
              as_transient := vs.vs_transient;
              as_returndata := vs.vs_returndata;
              as_logs := vs.vs_logs;
              as_pc := 0;
              as_call_ctx := vs.vs_call_ctx;
              as_tx_ctx := vs.vs_tx_ctx;
              as_block_ctx := vs.vs_block_ctx;
              as_code := vs.vs_code;
              as_prev_hashes := vs.vs_prev_hashes;
              as_outcomes := vs.vs_outcomes;
              as_requests := vs.vs_requests;
              as_pending_deletions := vs.vs_pending_deletions;
              as_gas_readings := [] |> in
  let st' = st with <| as_stack := [];
                       as_memory := word_to_bytes (1w:bytes32) T;
                       as_pc := 2 |> in
  let vs' = istore 0 (1w:bytes32) vs in
    inst_wf inst /\
    step_inst_base inst vs = OK vs' /\
    FST (generate_emit_ops inst 0 (init_plan_state 0)) =
      [SOEmit "SWAP1"; SOEmit "MSTORE"] /\
    venom_asm_rel FEMPTY ps vs st /\
    asm_steps FEMPTY FEMPTY [AsmOp "SWAP1"; AsmOp "MSTORE"] 2 st =
      AsmOK st' /\
    venom_asm_rel FEMPTY (init_plan_state 0) vs' st'
Proof
  EVAL_TAC >>
  simp[venom_asm_rel_def, plan_stack_rel_def, plan_spill_rel_def,
       memory_rel_def, read_byte_def, istore_def, mstore_def] >>
  rpt strip_tac >> Cases_on `i` >> simp[operand_val_def] >>
  Cases_on `n` >> simp[operand_val_def] >>
  qpat_x_assum `SUC (SUC _) < 2` mp_tac >> simp[]
QED

Theorem inst_memory_safe_alloc_fields:
  !alloc1 alloc2 inst vs vs'.
    alloc1.sa_spill_base = alloc2.sa_spill_base /\
    alloc1.sa_next_offset = alloc2.sa_next_offset /\
    inst_memory_safe alloc1 inst vs vs' ==>
    inst_memory_safe alloc2 inst vs vs'
Proof
  rpt strip_tac >>
  gvs[inst_memory_safe_def, step_mem_safe_def,
      source_memory_writes_disjoint_def]
QED

Theorem istore_emit_steps:
  !lo o2pc prog st off value rest.
    st.as_stack = value::off::rest /\
    asm_block_at prog st.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"] ==>
    asm_steps lo o2pc prog 2 st =
      AsmOK (st with <| as_stack := rest;
                       as_memory := mem_write32 (w2n off) value st.as_memory;
                       as_pc := st.as_pc + 2 |>)
Proof
  rpt strip_tac >> fs[asm_block_at_def] >>
  `EL st.as_pc prog = AsmOp "SWAP1"` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `EL (st.as_pc + 1) prog = AsmOp "MSTORE"` by
    (first_x_assum (qspec_then `1` mp_tac) >> simp[]) >>
  `LUPDATE value 1 (LUPDATE off 0 (value::off::rest)) =
     off::value::rest` by
    (simp[LIST_EQ_REWRITE, EL_LUPDATE] >> gen_tac >>
     Cases_on `x` >> simp[] >> Cases_on `n` >> simp[]) >>
  `LUPDATE (HD st.as_stack) 1
      (LUPDATE (EL 1 st.as_stack) 0 st.as_stack) = off::value::rest` by
    (simp[] >> ASM_REWRITE_TAC[]) >>
  `asm_step lo o2pc (AsmOp "SWAP1") st =
     AsmOK (asm_next (st with as_stack := off::value::rest))` by
    (qspecl_then [`lo`, `o2pc`, `1n`, `st`] mp_tac asm_step_swap_ok >>
     (impl_tac >- simp[]) >>
     pure_rewrite_tac[swap_name_def] >> ASM_REWRITE_TAC[]) >>
  SUBST1_TAC (DECIDE ``2 = SUC (SUC 0)``) >>
  SUBST1_TAC (DECIDE ``1 = SUC 0``) >>
  simp[Once asm_steps_def] >>
  rewrite_tac[DECIDE ``1 = SUC 0``] >>
  pure_once_rewrite_tac[asm_steps_def] >>
  simp[asm_step_def, asm_step_op_mstore, asm_mstore_def,
       asm_next_def, mem_write32_def, asm_state_component_equality]
QED

Resume gen_inst_ok_sim_reloc[istore]:
  fs[inst_wf_def] >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[step_inst_non_invoke, Once step_inst_base_def] >>
  Cases_on `inst.inst_operands` >> gvs[] >>
  Cases_on `t` >> gvs[] >>
  Cases_on `eval_operand h vs` >> gvs[] >>
  Cases_on `eval_operand h' vs` >> gvs[] >>
  strip_tac >> gvs[] >>
  qpat_x_assum `generate_regular_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_regular_inst_plan_def, compute_operands_def,
       generate_emit_ops_def, is_commutative_def,
       venom_to_evm_name_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  fs[python_stack_operands_def, ir_specific_operand_order_def] >>
  `!op. MEM op [h;h'] /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)` by (
    rpt strip_tac >>
    `MEM op (compute_operands inst)` by
      gvs[compute_operands_def, python_stack_operands_def,
          ir_specific_operand_order_def] >>
    qpat_assum `!x. MEM x (compute_operands inst) /\ is_var_operand x ==> _`
      (qspec_then `op` mp_tac) >> simp[]) >>
  `exact_two_planner_ready base' h h' ps1` by
    (irule istore_input_ownership_ready_probe >>
     qexistsl [`input_ops`, `next_liveness`, `ps`] >>
     ASM_REWRITE_TAC[]) >>
  `emit_input_plan BUMP [h;h'] next_liveness ps = (input_ops,ps1)` by
    (qpat_x_assum `emit_input_plan ISTORE _ _ _ = _` mp_tac >>
     simp[emit_input_plan_def, emit_one_input_def]) >>
  `prefix_spill_wf initial_fmp lo (input_ops ++ reorder_ops) ps` by
    (irule prefix_spill_wf_prefix >>
     qexists `[SOEmit "SWAP1"]` >>
     qpat_x_assum `prefix_spill_wf initial_fmp lo (FRONT _) ps` mp_tac >>
     simp[FRONT_APPEND_NOT_NIL]) >>
  `asm_block_at prog as.as_pc
     (execute_plan initial_fmp (input_ops ++ reorder_ops))` by
    (qpat_x_assum `asm_block_at prog as.as_pc (execute_plan initial_fmp _)` mp_tac >>
     simp[execute_plan_append, asm_block_at_append]) >>
  `!l. MEM (Label l) [h;h'] ==> IS_SOME (FLOOKUP lo l)` by (
    rpt strip_tac >>
    qpat_assum `!l. MEM (Label l) (compute_operands inst) ==> _`
      (qspec_then `l` mp_tac) >>
    (impl_tac >-
      gvs[compute_operands_def, python_stack_operands_def,
          ir_specific_operand_order_def]) >> simp[]) >>
  qspecl_then [`base'`, `h`, `h'`, `next_liveness`, `ps`, `input_ops`, `ps1`,
    `dfg`, `reorder_ops`, `ps4`, `initial_fmp`, `lo`, `o2pc`, `prog`, `vs`,
    `as`] mp_tac bump_input_reorder_venom_asm_rel >>
  (impl_tac >- (ASM_REWRITE_TAC[] >>
    fs[compute_operands_def, python_stack_operands_def,
       ir_specific_operand_order_def, exact_two_planner_ready_def] >>
    metis_tac[])) >>
  strip_tac >>
  `ps4.ps_stack = stack_pop 2 ps4.ps_stack ++ [h;h'] /\
   generated_plan_state_wf base'
     (ps4 with ps_stack := stack_pop 2 ps4.ps_stack)` by
    (irule bump_reorder_postpop_generated_wf >>
     qexistsl [`dfg`, `input_ops`, `next_liveness`, `ps`, `ps1`,
                `reorder_ops`] >>
     ASM_REWRITE_TAC[] >> fs[exact_two_planner_ready_def]) >>
  `operand_val vs lo h = SOME x /\ operand_val vs lo h' = SOME x'` by
    (conj_tac
     >- (qpat_assum `!op. MEM op (compute_operands inst) ==> _`
           (qspec_then `h` mp_tac) >>
         gvs[compute_operands_def, python_stack_operands_def,
             ir_specific_operand_order_def])
     >> qpat_assum `!op. MEM op (compute_operands inst) ==> _`
          (qspec_then `h'` mp_tac) >>
        gvs[compute_operands_def, python_stack_operands_def,
            ir_specific_operand_order_def]) >>
  `2 <= LENGTH ps4.ps_stack` by
    (qpat_assum `ps4.ps_stack = stack_pop 2 ps4.ps_stack ++ [h;h']`
       (mp_tac o AP_TERM ``LENGTH : operand list -> num``) >>
     pure_rewrite_tac[LENGTH_APPEND, LENGTH] >> decide_tac) >>
  `2 <= LENGTH as'.as_stack` by
    (fs[venom_asm_rel_def, plan_stack_rel_def] >> decide_tac) >>
  `plan_stack_rel lo vs (stack_pop 2 ps4.ps_stack)
     (DROP 2 as'.as_stack)` by
    (simp[stack_pop_def] >> irule plan_stack_rel_pop >>
     fs[venom_asm_rel_def]) >>
  `h <> dead_stack_marker /\ h' <> dead_stack_marker` by
    fs[compute_operands_def, python_stack_operands_def,
       ir_specific_operand_order_def] >>
  `EL 0 as'.as_stack = x'` by
    (qspecl_then [`lo`, `vs`, `ps4.ps_stack`, `as'.as_stack`, `0`]
       mp_tac plan_stack_rel_el >>
     (impl_tac >- fs[venom_asm_rel_def]) >>
     qpat_assum `ps4.ps_stack = stack_pop 2 ps4.ps_stack ++ [h;h']`
       (fn th => once_rewrite_tac[th]) >>
     simp[REVERSE_APPEND]) >>
  `EL 1 as'.as_stack = x` by
    (qspecl_then [`lo`, `vs`, `ps4.ps_stack`, `as'.as_stack`, `1`]
       mp_tac plan_stack_rel_el >>
     (impl_tac >- fs[venom_asm_rel_def]) >>
     qpat_assum `ps4.ps_stack = stack_pop 2 ps4.ps_stack ++ [h;h']`
       (fn th => once_rewrite_tac[th]) >>
     simp[REVERSE_APPEND]) >>
  `?rest. as'.as_stack = x'::x::rest /\
          plan_stack_rel lo vs (stack_pop 2 ps4.ps_stack) rest` by
    (qexists `DROP 2 as'.as_stack` >> ASM_REWRITE_TAC[] >>
     Cases_on `as'.as_stack` >- gvs[] >>
     Cases_on `t` >- gvs[] >> gvs[]) >>
  `as'.as_pc = as.as_pc +
     (LENGTH (FLAT (MAP (exec_stack_op initial_fmp) input_ops)) +
      LENGTH (FLAT (MAP (exec_stack_op initial_fmp) reorder_ops)))` by
    (qpat_assum `as'.as_pc = _` mp_tac >>
     simp[execute_plan_append, execute_plan_def]) >>
  `asm_block_at prog as'.as_pc [AsmOp "SWAP1"; AsmOp "MSTORE"]` by
    (qpat_assum `asm_block_at prog as.as_pc
       (execute_plan initial_fmp
         (input_ops ++ reorder_ops ++ [SOEmit "SWAP1"; SOEmit "MSTORE"]))`
       mp_tac >>
     PURE_REWRITE_TAC[APPEND_ASSOC, execute_plan_append,
       asm_block_at_append] >> strip_tac >>
     qpat_assum `asm_block_at prog (as.as_pc + LENGTH (_ ++ _)) _`
       (fn th => mp_tac (SIMP_RULE (srw_ss())
         [execute_plan_def, exec_stack_op_def, LENGTH_APPEND] th)) >>
     qpat_assum `as'.as_pc = _` (fn th => rewrite_tac[GSYM th]) >>
     simp[]) >>
  qabbrev_tac `as2 = as' with <|
    as_stack := rest;
    as_memory := mem_write32 (w2n x) x' as'.as_memory;
    as_pc := as'.as_pc + 2 |>` >>
  `asm_steps lo o2pc prog 2 as' = AsmOK as2` by
    (unabbrev_all_tac >> irule istore_emit_steps >> ASM_REWRITE_TAC[]) >>
  `inst_memory_safe ps4.ps_alloc inst vs (istore (w2n x) x' vs)` by
    (irule inst_memory_safe_alloc_fields >>
     qexists `(release_dead_spills next_liveness
       (ps4 with ps_stack := stack_pop 2 ps4.ps_stack)).ps_alloc` >>
     simp[release_dead_spills_spill_base,
          release_dead_spills_next_offset] >>
     first_assum ACCEPT_TAC) >>
  `w2n x + 32 <= ps4.ps_alloc.sa_spill_base \/
   ps4.ps_alloc.sa_next_offset <= w2n x \/
   ps4.ps_alloc.sa_next_offset <= ps4.ps_alloc.sa_spill_base` by
    (qpat_x_assum `inst_memory_safe ps4.ps_alloc inst vs _` mp_tac >>
     simp[inst_memory_safe_def, source_memory_writes_disjoint_def,
          source_memory_write_ranges_def, fixed_source_write_range_def]) >>
  `!op. operand_val (istore (w2n x) x' vs) lo op = operand_val vs lo op` by
    (Cases >> simp[operand_val_def, istore_def, mstore_def]) >>
  `plan_spill_rel lo vs ps4.ps_spilled as'.as_memory` by
    (qpat_assum `venom_asm_rel lo ps4 vs as'`
       (fn th => ACCEPT_TAC (cj 2 (REWRITE_RULE[venom_asm_rel_def] th)))) >>
  `venom_asm_rel lo
     (ps4 with ps_stack := stack_pop 2 ps4.ps_stack)
     (istore (w2n x) x' vs) as2` by
    (unabbrev_all_tac >> simp[venom_asm_rel_def] >>
     conj_tac
     >- (qpat_x_assum `plan_stack_rel lo vs (stack_pop 2 ps4.ps_stack) rest`
           mp_tac >> simp[plan_stack_rel_def]) >>
     conj_tac
     >- (irule plan_spill_rel_preserved >>
         qexistsl [`as'.as_memory`, `vs`] >>
         conj_tac
         >- (rpt strip_tac >> irule mem_write32_read32_disjoint >>
             `ps4.ps_alloc.sa_spill_base <= off /\
              off + 32 <= ps4.ps_alloc.sa_next_offset` by
               (qpat_x_assum `generated_plan_state_wf base'
                    (ps4 with ps_stack := stack_pop 2 ps4.ps_stack)` mp_tac >>
                simp[generated_plan_state_wf_def, spill_alloc_layout_wf_def] >>
                metis_tac[]) >>
             decide_tac) >>
         simp[]) >>
     conj_tac
     >- (irule memory_rel_mstore_mem_write32 >>
         qpat_assum `venom_asm_rel lo ps4 vs as'`
           (fn th => ACCEPT_TAC (cj 3 (REWRITE_RULE[venom_asm_rel_def] th)))) >>
     qpat_assum `venom_asm_rel lo ps4 vs as'`
       (fn th => STRIP_ASSUME_TAC (REWRITE_RULE[venom_asm_rel_def] th)) >>
     ASM_REWRITE_TAC[] >> simp[istore_def, mstore_def]) >>
  `venom_asm_rel lo
     (release_dead_spills next_liveness
       (ps4 with ps_stack := stack_pop 2 ps4.ps_stack))
     (istore (w2n x) x' vs) as2` by
    (irule venom_asm_rel_release_dead_spills >> ASM_REWRITE_TAC[]) >>
  qexistsl [`LENGTH (execute_plan initial_fmp (input_ops ++ reorder_ops)) + 2`,
             `as2`] >>
  gvs[asm_steps_add, execute_plan_append, LENGTH_APPEND,
      execute_plan_def, exec_stack_op_def] >>
  simp[Abbr `as2`]
QED

(* Saved counterevidence, unchanged apart from the required full literal. *)
Theorem istore_spill_overlap_mismatch:
  let vs0 = (init_venom_state "entry") with <|
              vs_memory := word_to_bytes (1w:bytes32) T;
              vs_vars := FEMPTY |+ ("spill",(0w:bytes32)) |> in
  let ps0 = (init_plan_state 0) with <|
              ps_stack := [Lit (0w:bytes32); Lit (1w:bytes32)];
              ps_spilled := FEMPTY |+ (Var "spill",0);
              ps_alloc := <| sa_free_slots := [];
                             sa_next_offset := 32;
                             sa_spill_base := 0 |> |> in
  let as0 = <| as_stack := [(1w:bytes32); (0w:bytes32)];
               as_memory := word_to_bytes (0w:bytes32) T;
               as_accounts := vs0.vs_accounts;
               as_transient := vs0.vs_transient;
               as_returndata := vs0.vs_returndata;
               as_logs := vs0.vs_logs;
               as_pc := 0;
               as_call_ctx := vs0.vs_call_ctx;
               as_tx_ctx := vs0.vs_tx_ctx;
               as_block_ctx := vs0.vs_block_ctx;
               as_code := vs0.vs_code;
               as_prev_hashes := vs0.vs_prev_hashes;
               as_outcomes := vs0.vs_outcomes;
               as_requests := vs0.vs_requests;
               as_pending_deletions := vs0.vs_pending_deletions;
               as_gas_readings := [] |> in
  let vs1 = istore 0 (1w:bytes32) vs0 in
  let as1 = as0 with <| as_stack := [];
                        as_memory := word_to_bytes (1w:bytes32) T;
                        as_pc := 2 |> in
    venom_asm_rel FEMPTY ps0 vs0 as0 /\
    step_mem_safe ps0.ps_alloc vs0 vs1 /\
    asm_steps FEMPTY FEMPTY [AsmOp "SWAP1"; AsmOp "MSTORE"] 2 as0 =
      AsmOK as1 /\
    ~venom_asm_rel FEMPTY (ps0 with ps_stack := []) vs1 as1
Proof
  simp[venom_asm_rel_def, plan_stack_rel_def, plan_spill_rel_def,
       memory_rel_def, step_mem_safe_def, read_byte_def,
       istore_def, mstore_def, init_venom_state_def, init_plan_state_def,
       asm_steps_def, asm_step_def, asm_step_op_def, asm_swap_def,
       asm_mstore_def, asm_next_def, asm_expand_memory_def, LET_THM,
       venomMemPropsTheory.dimindex_256,
       vfmTypesTheory.word_to_bytes_word_of_bytes_256] >>
  conj_tac
  >- (conj_tac
      >- (rpt strip_tac >> Cases_on `i` >> simp[operand_val_def] >>
          Cases_on `n` >> simp[operand_val_def] >>
          qpat_x_assum `SUC (SUC _) < 2` mp_tac >> simp[])
      >> rpt strip_tac >>
         gvs[finite_mapTheory.FLOOKUP_UPDATE, operand_val_def, lookup_var_def,
             byteTheory.LENGTH_word_to_bytes, TAKE_LENGTH_ID_rwt, venomMemPropsTheory.dimindex_256,
             vfmTypesTheory.word_to_bytes_word_of_bytes_256]) >>
  conj_tac
  >- (rpt strip_tac >>
      simp[EL_APPEND1, byteTheory.LENGTH_word_to_bytes]) >>
  conj_tac
  >- (CONV_TAC (LHS_CONV EVAL) >>
      simp[venomMemPropsTheory.dimindex_256,
           byteTheory.word_to_bytes_def, byteTheory.LENGTH_word_to_bytes_aux,
           rich_listTheory.DROP_LENGTH_NIL, empty_call_context_def,
           empty_tx_context_def, empty_block_context_def]) >>
  qexists `Var "spill"` >> qexists `0` >>
  simp[finite_mapTheory.FLOOKUP_UPDATE, operand_val_def, lookup_var_def,
       dead_stack_marker_def, byteTheory.LENGTH_word_to_bytes,
       TAKE_LENGTH_ID_rwt, venomMemPropsTheory.dimindex_256,
       vfmTypesTheory.word_to_bytes_word_of_bytes_256]
QED

Resume gen_inst_ok_sim_reloc[some_name]:
  qspecl_then [`fuel`, `ctx`, `lo`, `o2pc`, `prog`, `liveness`, `dfg`, `cfg`,
    `fn`, `inst`, `next_liveness`, `is_halting`, `next_is_term`, `bb_label`,
    `base'`, `ps`, `vs`, `as`, `ops`, `ps'`, `name`, `initial_fmp`]
    mp_tac regular_inst_ok_sim >>
  simp[] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Finalise gen_inst_ok_sim_reloc

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >> drule_all gen_inst_ok_sim_reloc >> simp[]
QED
*)
Theorem gen_inst_ok_sim:
  !fuel ctx lo o2pc prog
   liveness dfg cfg fn inst next_liveness is_halting
   next_is_term bb_label base ps vs as ops ps'.
    lo = SND (compute_label_offsets prog) /\
    o2pc = build_offset_to_pc prog /\
    inst.inst_opcode <> INVOKE /\
    (* GAS readings are opaque at this level: venom_asm_rel deliberately does
       not relate them to Venom's GAS value.  The frame-aware invariant owns
       GAS, as it owns INVOKE. *)
    inst.inst_opcode <> GAS /\
    (* inst_wf fixes only the output count of the zero-operand reads; extra
       operands would be left on the assembly stack by the EVM opcode. *)
    (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
    (* Source memory reads avoid the compiler-owned spill interval, mirroring
       source_memory_writes_disjoint and the context-level
       source_memory_reads_disjoint; memory_rel says nothing inside it. *)
    EVERY (\(off,len). len = 0 \/ off + len <= ps'.ps_alloc.sa_spill_base \/
                       ps'.ps_alloc.sa_next_offset <= off)
      (source_memory_read_ranges inst vs) /\
    generated_plan_state_wf base ps /\
    codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\
    (* Jumps are simulated against the frame invariant (genFrameSim), whose
       statements carry the join-reorder and target-resolution premises a
       jump needs and land at the target block's pc. DJMP resolves the
       selector as a code address and checks the label against its targets. *)
    ~MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
    (* Dischargeable at block level from codegen_ready_fn + MEM bb/inst *)
    inst_wf inst /\
    (* The EVM has LOG0 to LOG4 only; inst_wf allows larger topic counts. *)
    (inst.inst_opcode = LOG ==>
     ?tc rest. inst.inst_operands = Lit tc :: rest /\ w2n tc <= 4) /\
    (* ASSERT's failure branch pushes the shared revert label. *)
    (inst.inst_opcode = ASSERT ==> IS_SOME (FLOOKUP lo "revert")) /\
    (* EVM compatibility: DUP depth limit. Dischargeable from evm_compatible
       (LOG tc <= 4, INVOKE args bounded by fn arity). Pipeline obligation. *)
    LENGTH (compute_operands inst) <= 16 /\
    (* Stack depth after input emission >= operand count.
       Dischargeable from plan_state invariant (stack tracks emitted inputs). *)
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (* Every variable input must be owned by the planner: each is either
       shallow enough to duplicate or available from the spill map.
       generated_plan_state_wf is structural and does not imply ownership. *)
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      (?d. stack_get_depth op ps.ps_stack = SOME d /\ d <= 15) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (* Label resolution: all label operands in label_offsets.
       Pipeline obligation from compute_label_offsets over full program. *)
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
    (* Labels defined in the instruction's own code resolve to their own
       positions (labels are unique in prog). *)
    (!lbl i. i < LENGTH (execute_plan initial_fmp ops) /\
             EL i (execute_plan initial_fmp ops) = AsmLabel lbl ==>
             ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
                   FLOOKUP o2pc off = SOME (as.as_pc + i)) /\
    (* Cross-layer operand evaluation agreement.  In particular, Label
       operands must agree between vs_labels and generated label offsets. *)
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op vs = operand_val vs lo op) /\
    (* DFG alias soundness: planner-equivalent operands denote the same
       runtime word under the current value state and label environment.
       This is an explicit pipeline obligation for alias-only reorder steps. *)
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val vs lo op = operand_val vs lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    (* SSA freshness: output variables not yet in plan state.
       Dischargeable from ssa_form + plan_state invariant
       (plan tracks defined vars, SSA ensures no redefinition). *)
    EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
                      inst.inst_outputs) ps.ps_stack /\
    (!op. op IN FDOM ps.ps_spilled ==>
          EVERY (\out. case op of Var x => x <> out | _ => T)
                inst.inst_outputs) /\
    (* PHI soundness: stack-found phi var evaluates to resolved phi value.
       Dischargeable from block entry invariant: predecessor placed the
       resolved PHI value at the expected stack position. *)
    (!dist prev val_op.
       inst.inst_opcode = PHI /\
       stack_get_phi_depth (FILTER is_var_operand inst.inst_operands)
         ps.ps_stack = SOME dist /\
       vs.vs_prev_bb = SOME prev /\
       resolve_phi prev inst.inst_operands = SOME val_op ==>
       operand_val vs lo (stack_peek dist ps.ps_stack) =
         eval_operand val_op vs) /\
    (* A spill offset is pushed as a constant, so it fits in a word
       (codegen_assembly's assembly_target_safe gives this).  The
       prefix_spill_wf premise covers FRONT ops only, so it says nothing
       about a plan that ends in a restore, as an ASSIGN of a spilled
       variable's plan does. *)
    (!off. MEM (SORestore off) ops ==> off < dimword (:256)) /\
    (* Spill well-formedness for prefix ops.
       Dischargeable: provable from generate_inst_plan output
       (plan generator produces spill-well-formed prefixes). *)
    prefix_spill_wf initial_fmp lo (FRONT ops) ps /\
    venom_asm_rel lo ps vs as /\
    (!bound. inst.inst_opcode = INITIAL_FMP /\ inst.inst_operands = [Lit bound] ==>
       (n2w (initial_fmp_value initial_fmp (w2n bound)) : bytes32) =
       n2w (initial_fmp_value (w2n vs.vs_initial_fmp) (w2n bound))) /\
    n2w initial_fmp = vs.vs_initial_fmp /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan initial_fmp ops) ==>
    !vs'. step_inst fuel ctx inst vs = OK vs' /\
          inst_memory_safe ps'.ps_alloc inst vs vs' ==>
      ?n as'.
        asm_steps lo o2pc prog n as = AsmOK as' /\
        venom_asm_rel lo ps' vs' as' /\
        (~is_terminator inst.inst_opcode ==>
         as'.as_pc = as.as_pc + LENGTH (execute_plan initial_fmp ops))
Proof
  rpt strip_tac >>
  Cases_on `initial_fmp < dimword (:256)`
  >- ok_case_lemma_tac gen_inst_ok_sim_reloc >>
  reverse (Cases_on `inst.inst_opcode = INITIAL_FMP`)
  >- (
    `!b. ~MEM (SOInitialFmp b) ops` by
      (qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
       qpat_assum `inst.inst_opcode <> INITIAL_FMP` mp_tac >>
       qpat_assum `~MEM inst.inst_opcode [JMP; JNZ; DJMP]` mp_tac >>
       qpat_assum `inst.inst_opcode <> INVOKE` mp_tac >>
       POP_ASSUM_LIST (K ALL_TAC) >>
       simp[] >> ntac 4 strip_tac >> gen_tac >>
       (* The shuffle generators only emit their own stack operations. *)
       `!a p. ~MEM (SOInitialFmp b) (FST (do_restore a p))` by
         simp[do_restore_def, optionTheory.option_case_compute, COND_RAND] >>
       `!d p. ~MEM (SOInitialFmp b) (FST (do_spill_at d p))` by
         simp[do_spill_at_def, do_spill_tos_def, pairTheory.ELIM_UNCURRY,
              COND_RAND] >>
       `!items : operand list. !acc offs al.
          ~MEM (SOInitialFmp b) acc ==>
          ~MEM (SOInitialFmp b)
            (FST (FOLDL (\x item.
              (FST x ++ [SOSpill (FST (alloc_spill_slot (SND (SND x))))],
               SNOC (FST (alloc_spill_slot (SND (SND x)))) (FST (SND x)),
               SND (alloc_spill_slot (SND (SND x))))) (acc,offs,al) items))` by
         (Induct >> simp[]) >>
       `!d p. ~MEM (SOInitialFmp b) (FST (do_swap d p))` by
         (rpt gen_tac >> simp[do_swap_def] >> rpt (IF_CASES_TAC >> simp[]) >>
          simp[pairTheory.ELIM_UNCURRY, MEM_MAP]) >>
       `!d p. ~MEM (SOInitialFmp b) (FST (do_dup d p))` by
         (rpt gen_tac >> simp[do_dup_def] >> rpt (IF_CASES_TAC >> simp[]) >>
          simp[pairTheory.ELIM_UNCURRY, MEM_FLAT, MEM_MAP, PULL_EXISTS,
               COND_RAND, COND_RATOR]) >>
       `!aa p. ~MEM (SOInitialFmp b) (FST (restore_spilled_plan aa p))` by
         (Induct >> simp[restore_spilled_plan_def, pairTheory.ELIM_UNCURRY]) >>
       `!fuel aa a f n p.
          ~MEM (SOInitialFmp b) (FST (reduce_depth_plan fuel aa a f n p))` by
         (Induct >- simp[reduce_depth_plan_def] >>
          rpt gen_tac >> simp[Once reduce_depth_plan_def] >>
          Cases_on `f + 1 < n` >> simp[] >>
          Cases_on `stack_get_unfixed_depth a f n p.ps_stack` >> simp[] >>
          rename1 `stack_get_unfixed_depth _ _ _ _ = SOME dist` >>
          Cases_on `dist <= 16` >> simp[] >>
          Cases_on `select_spill_candidate p.ps_stack aa dist n` >>
          simp[pairTheory.ELIM_UNCURRY]) >>
       `!test (x : stack_op list # plan_state) y.
          MEM (SOInitialFmp b) (FST (if test then x else y)) =
          (if test then MEM (SOInitialFmp b) (FST x)
           else MEM (SOInitialFmp b) (FST y))` by
         (rpt gen_tac >> Cases_on `test` >> simp[]) >>
       `!opt x (f : num -> stack_op list # plan_state).
          MEM (SOInitialFmp b) (FST (case opt of NONE => x | SOME a => f a)) =
          (case opt of NONE => MEM (SOInitialFmp b) (FST x)
             | SOME a => MEM (SOInitialFmp b) (FST (f a)))` by
         (gen_tac >> Cases_on `opt` >> simp[]) >>
       `!g aa i a p. ~MEM (SOInitialFmp b) (FST (reorder_one g aa i a p))` by
         (simp[reorder_one_def, pairTheory.ELIM_UNCURRY] >>
          simp[optionTheory.option_case_compute]) >>
       `!aa p. ~MEM (SOInitialFmp b) (FST (reorder_prepare_plan aa p))` by
         (rpt gen_tac >> simp[reorder_prepare_plan_def, pairTheory.ELIM_UNCURRY] >>
          qmatch_goalsub_abbrev_tac `FOLDL advance start work` >>
          qspecl_then [`\acc : stack_op list # plan_state. ~MEM (SOInitialFmp b) (FST acc)`,
                        `advance`, `advance`, `work`, `start`]
            mp_tac FOLDL_CONG_invariant >> simp[Abbr `start`, Abbr `advance`]) >>
       `!g aa p. ~MEM (SOInitialFmp b) (FST (reorder_plan g aa p))` by
         (rpt gen_tac >> simp[reorder_plan_def, pairTheory.ELIM_UNCURRY] >>
          qmatch_goalsub_abbrev_tac `FOLDL advance start work` >>
          qspecl_then [`\acc : stack_op list # plan_state. ~MEM (SOInitialFmp b) (FST acc)`,
                        `advance`, `advance`, `work`, `start`]
            mp_tac FOLDL_CONG_invariant >> simp[Abbr `start`, Abbr `advance`]) >>
       `!aa p. ~MEM (SOInitialFmp b) (FST (popmany_individual aa p))` by
         (rpt gen_tac >> simp[popmany_individual_def, pairTheory.ELIM_UNCURRY] >>
          qmatch_goalsub_abbrev_tac `FOLDL advance start work` >>
          qspecl_then [`\acc : stack_op list # plan_state. ~MEM (SOInitialFmp b) (FST acc)`,
                        `advance`, `advance`, `work`, `start`]
            mp_tac FOLDL_CONG_invariant >>
          simp[Abbr `start`, Abbr `advance`, optionTheory.option_case_compute]) >>
       `!aa p. ~MEM (SOInitialFmp b) (FST (popmany_plan aa p))` by
         (gen_tac >> Cases_on `aa` >> simp[popmany_plan_def, pairTheory.ELIM_UNCURRY]) >>
       `!opc live a p. ~MEM (SOInitialFmp b) (FST (emit_one_input opc live a p))` by
         (rpt gen_tac >> Cases_on `a` >>
          simp[emit_one_input_def, pairTheory.ELIM_UNCURRY] >>
          simp[optionTheory.option_case_compute]) >>
       `!aa opc live p. ~MEM (SOInitialFmp b) (FST (emit_input_plan opc aa live p))` by
         (Induct >> simp[emit_input_plan_def, pairTheory.ELIM_UNCURRY]) >>
       `!g i live term p.
          ~MEM (SOInitialFmp b) (FST (optimistic_swap_plan g i live term p))` by
         simp[optimistic_swap_plan_def, optionTheory.option_case_compute] >>
       `!i live halt p. ~MEM (SOInitialFmp b) (FST (generate_phi_plan i live halt p))` by
         simp[generate_phi_plan_def, pairTheory.ELIM_UNCURRY,
              optionTheory.option_case_compute] >>
       `!i p. ~MEM (SOInitialFmp b) (FST (generate_offset_plan i p))` by
         (rpt gen_tac >> Cases_on `EL 1 i.inst_operands` >>
          simp[generate_offset_plan_def]) >>
       `!i n p. i.inst_opcode <> INITIAL_FMP /\ i.inst_opcode <> JMP /\
                  i.inst_opcode <> JNZ /\ i.inst_opcode <> DJMP /\ i.inst_opcode <> INVOKE ==>
          ~MEM (SOInitialFmp b) (FST (generate_emit_ops i n p))` by
         (rpt gen_tac >> strip_tac >> Cases_on `venom_to_evm_name i.inst_opcode` >>
          simp[generate_emit_ops_def, bump_emit_ops_def, pairTheory.ELIM_UNCURRY]) >>
       `~MEM (SOInitialFmp b)
          (FST (generate_regular_inst_plan liveness dfg cfg fn inst
                  next_liveness is_halting next_is_term bb_label ps))` by
         simp[generate_regular_inst_plan_def, pairTheory.ELIM_UNCURRY] >>
       qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
       simp[generate_inst_plan_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
       metis_tac[pairTheory.FST]) >>
    `!xs. (!b. ~MEM (SOInitialFmp b) xs) ==>
       execute_plan initial_fmp xs = execute_plan (w2n vs.vs_initial_fmp) xs` by
      (Induct >> simp[execute_plan_def] >>
       rpt strip_tac >> Cases_on `h` >> gvs[exec_stack_op_def, execute_plan_def] >>
       TRY (rename1 `exec_stack_op _ (SOPush op) = _` >>
            Cases_on `op` >> simp[exec_stack_op_def] >> NO_TAC) >>
       qpat_x_assum `!b. b <> n /\ _` (qspec_then `n` mp_tac) >> simp[]) >>
    `!xs q. (!b. ~MEM (SOInitialFmp b) xs) ==>
       prefix_spill_wf initial_fmp lo xs q =
       prefix_spill_wf (w2n vs.vs_initial_fmp) lo xs q` by
      (Induct >> simp[prefix_spill_wf_def] >>
       rpt strip_tac >> Cases_on `h` >> gvs[apply_prefix_op_def] >>
       qpat_x_assum `!b. b <> n /\ _` (qspec_then `n` mp_tac) >> simp[]) >>
    `!b. ~MEM (SOInitialFmp b) (FRONT ops)` by
      (Cases_on `ops = []` >- simp[FRONT_DEF] >>
       `FRONT ops ++ [LAST ops] = ops` by simp[APPEND_FRONT_LAST] >>
       pop_assum (fn th =>
         qpat_assum `!b. ~MEM (SOInitialFmp b) ops`
           (mp_tac o PURE_ONCE_REWRITE_RULE [GSYM th])) >> simp[]) >>
    `execute_plan initial_fmp ops = execute_plan (w2n vs.vs_initial_fmp) ops`
      by metis_tac[] >>
    `prefix_spill_wf (w2n vs.vs_initial_fmp) lo (FRONT ops) ps`
      by metis_tac[] >>
    (* Only the interpretation changes; the planner and step are unchanged. *)
    qpat_x_assum `execute_plan initial_fmp ops = _`
      (fn th => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [th]) >>
                PURE_ONCE_REWRITE_TAC[th]) >>
    `(n2w (w2n vs.vs_initial_fmp) : bytes32) = vs.vs_initial_fmp` by simp[] >>
    `w2n vs.vs_initial_fmp < dimword (:256)` by simp[wordsTheory.w2n_lt] >>
    ok_case_lemma_tac
      (Q.INST [`initial_fmp` |-> `w2n vs.vs_initial_fmp`] gen_inst_ok_sim_reloc)) >>
  qpat_x_assum `lo = SND (compute_label_offsets prog)` kall_tac >>
  `?bound out. inst.inst_operands = [Lit bound] /\ inst.inst_outputs = [out]` by
    (qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def, LENGTH_EQ_1] >>
     metis_tac[]) >>
  `vs' = update_var out (n2w (initial_fmp_value initial_fmp (w2n bound))) vs` by
    (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
     qpat_assum `!b. inst.inst_opcode = INITIAL_FMP /\ _ ==> _`
       (qspec_then `bound` mp_tac) >> simp[]) >>
  qpat_x_assum `!b. inst.inst_opcode = INITIAL_FMP /\ _ ==> _` kall_tac >>
  `~MEM (Var out) ps.ps_stack /\ Var out NOTIN FDOM ps.ps_spilled` by
    (conj_tac >> strip_tac
     >- (qpat_assum `EVERY _ ps.ps_stack`
           (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         disch_then (qspec_then `Var out` mp_tac) >> simp[])
     >- (qpat_assum `!op. op IN FDOM ps.ps_spilled ==> _`
           (qspec_then `Var out` mp_tac) >> simp[])) >>
  qabbrev_tac `emit = ps with ps_stack := SNOC (Var out) ps.ps_stack` >>
  qabbrev_tac `push = SOInitialFmp (w2n bound)` >>
  `?tail q. ops = push :: tail /\ ps' = release_dead_spills next_liveness q /\
    (if MEM out next_liveness then
       optimistic_swap_plan dfg inst next_liveness next_is_term emit = (tail,q)
     else if is_halting then tail = [] /\ q = emit
     else tail = [SOPop 1] /\ q = ps)` by
    (qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[generate_inst_plan_def, is_pre_codegen_opcode_def,
          is_unlowered_fmp_opcode_def, is_unlowered_internal_call_opcode_def,
          is_param_opcode_def] >>
     Cases_on `MEM out next_liveness` >> Cases_on `is_halting` >>
     simp[generate_regular_inst_plan_def, compute_operands_def,
          generate_emit_ops_def, stack_pop_def, stack_push_def, Abbr `push`,
          Abbr `emit`, cj 1 popmany_plan_def, initial_fmp_dead_popmany] >>
     TRY (pairarg_tac >> simp[]) >> metis_tac[]) >>
  `asm_block_at prog as.as_pc (execute_plan initial_fmp [push]) /\
   asm_block_at prog (as.as_pc + 1) (execute_plan initial_fmp tail)` by
    (qpat_x_assum `asm_block_at _ _ _` mp_tac >>
     simp[execute_plan_def, exec_stack_op_def, asm_block_at_cons, Abbr `push`]) >>
  `?mid. asm_steps lo o2pc prog 1 as = AsmOK mid /\
         venom_asm_rel lo emit vs' mid /\ mid.as_pc = as.as_pc + 1` by
    (simp[Abbr `emit`] >> irule initial_fmp_emit_update_var_bridge >>
     fs[Abbr `push`]) >>
  `asm_block_at prog mid.as_pc (execute_plan initial_fmp tail)` by simp[] >>
  `?st. asm_steps lo o2pc prog (LENGTH (execute_plan initial_fmp tail)) mid = AsmOK st /\
        venom_asm_rel lo q vs' st /\
        st.as_pc = mid.as_pc + LENGTH (execute_plan initial_fmp tail)` by
    (Cases_on `MEM out next_liveness`
     >- (qpat_x_assum `if MEM out next_liveness then _ else _` mp_tac >>
         simp[] >> disch_tac >>
         `generated_plan_state_wf base' emit` by
           (simp[Abbr `emit`, GSYM stack_push_def] >>
            irule generated_plan_state_wf_push >> simp[]) >>
         `prefix_spill_wf initial_fmp lo (FRONT tail) emit` by
           (Cases_on `tail` >- simp[prefix_spill_wf_def] >>
            qpat_x_assum `optimistic_swap_plan _ _ _ _ _ = _` mp_tac >>
            simp[optimistic_swap_plan_def] >> rpt (IF_CASES_TAC >> simp[]) >>
            CASE_TAC >> simp[] >> strip_tac >>
            rename1 `stack_get_depth _ emit.ps_stack = SOME dist` >>
            `dist < LENGTH emit.ps_stack` by metis_tac[stack_get_depth_bound] >>
            `prefix_spill_wf initial_fmp lo (h::t) emit` by
              (irule generated_do_swap_initial_fmp_front_transport >>
               conj_tac >- (qexistsl [`dist`, `q`] >> simp[]) >>
               conj_tac >- (qexists `base'` >> simp[]) >>
               qexistsl [`w2n bound`, `ps`] >> fs[Abbr `push`]) >>
            irule prefix_spill_wf_prefix >> qexists `[LAST (h::t)]` >>
            simp[APPEND_FRONT_LAST]) >>
         drule_all optimistic_swap_plan_postfix_sim >>
         disch_then (qspec_then `o2pc` strip_assume_tac) >>
         qexists `st'` >> gvs[])
     >> Cases_on `is_halting`
     >- (gvs[] >> qexists `mid` >> simp[execute_plan_def, asm_steps_def]) >>
     qpat_x_assum `if MEM out next_liveness then _ else _` mp_tac >>
     simp[] >> strip_tac >>
     qpat_x_assum `tail = _` SUBST_ALL_TAC >>
     qpat_x_assum `q = _` SUBST_ALL_TAC >>
     `stack_get_depth (Var out) emit.ps_stack = SOME 0` by
       simp[Abbr `emit`, GSYM stack_push_def, stack_get_depth_push] >>
     `popmany_plan [Var out] emit = ([SOPop 1],ps)` by
       simp[Abbr `emit`, initial_fmp_dead_popmany] >>
     drule_all popmany_plan_top_singleton_sim >>
     disch_then (qspec_then `o2pc` mp_tac) >> simp[]) >>
  qexistsl [`1 + LENGTH (execute_plan initial_fmp tail)`, `st`] >>
  conj_tac >- (irule asm_steps_compose_ok >> qexists `mid` >> simp[]) >>
  conj_tac >- (simp[] >> irule venom_asm_rel_release_dead_spills >> gvs[]) >>
  simp[execute_plan_def, exec_stack_op_def, Abbr `push`] >> decide_tac
QED

(* ===== Prepare params plan simulation (entry block) ===== *)

(* When get_params returns [], prepare_params_plan returns ([], ps) *)
Theorem prepare_params_plan_nil:
  !liveness fn ps.
    get_params (HD fn.fn_blocks).bb_instructions = [] ==>
    prepare_params_plan liveness fn ps = ([], ps)
Proof
  rpt strip_tac >> simp[prepare_params_plan_def]
QED

(* ===== generate_block_plan decomposition ===== *)

(* When all instructions are non-PARAM, the current recursive block planner
   decomposes into label, cleanup, and the instruction suffix plan. *)
Theorem gen_block_plan_decompose:
  !liveness dfg cfg fn bb ps block_ops ps'.
    EVERY (\inst. ~is_param_opcode inst.inst_opcode) bb.bb_instructions /\
    bb.bb_instructions <> [] /\
    generate_block_plan liveness dfg cfg fn bb ps = SOME (block_ops, ps') ==>
    ?clean_ops ps2 inst_ops.
      ((LENGTH (cfg_preds_of cfg bb.bb_label) = 1 /\
        clean_stack_plan liveness cfg fn bb ps = (clean_ops, ps2)) \/
       (LENGTH (cfg_preds_of cfg bb.bb_label) <> 1 /\
        clean_ops = [] /\ ps2 = ps)) /\
      generate_block_insts_plan liveness dfg cfg fn bb.bb_label
        (bb_is_halting bb) 0 (LENGTH bb.bb_instructions) 0
        bb.bb_instructions ps2 = SOME (inst_ops, ps') /\
      block_ops = [SOLabel bb.bb_label] ++ clean_ops ++ inst_ops
Proof
  rpt strip_tac >>
  `non_param_insts bb = bb.bb_instructions`
    by metis_tac[non_param_insts_all_neq] >>
  `get_params bb.bb_instructions = []` by metis_tac[get_params_nil] >>
  `(if bb = HD fn.fn_blocks then prepare_params_plan liveness fn ps
     else ([],ps)) = ([],ps)`
    by (Cases_on `bb = HD fn.fn_blocks` >> gvs[prepare_params_plan_nil]) >>
  Cases_on `LENGTH (cfg_preds_of cfg bb.bb_label) = 1` >>
  Cases_on `clean_stack_plan liveness cfg fn bb ps` >>
  qpat_x_assum `generate_block_plan _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_block_plan_def] >>
  Cases_on `generate_block_insts_plan liveness dfg cfg fn bb.bb_label
    (bb_is_halting bb) 0 (LENGTH bb.bb_instructions) 0 bb.bb_instructions
    (if LENGTH (cfg_preds_of cfg bb.bb_label) = 1 then r else ps)` >>
  gvs[] >>
  Cases_on `x` >> gvs[] >> metis_tac[]
QED
