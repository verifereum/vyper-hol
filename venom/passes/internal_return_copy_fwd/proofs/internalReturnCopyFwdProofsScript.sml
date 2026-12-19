(*
 * Internal Return Copy Forwarding — Proofs
 *
 * Proves CFG compatibility and wf_function preservation of the transform,
 * and a concrete non-vacuity witness (ircf_witness_ctx) for
 * ircf_pass_correct (internalReturnCopyFwdSim): every premise holds and ircf
 * forwards a post-invoke return-buffer MCOPY, eliminating the copy.
 *)

Theory internalReturnCopyFwdProofs
Ancestors
  invokeCopyFwdTransport
  internalReturnCopyFwdSim internalReturnCopyFwdDefs invokeCopyFwdCommonDefs
  readonlyMemoryArgsProps dfgDefs
  readonlyMemoryArgsDefs callLayoutDefs memLocDefs o1PassContract
  ptrDiscipline ptrSafeRun ptrOkCheck unitTransformDefs copyFwdEquiv passSharedDefs venomWf
  venomInst venomInstProps venomExecSemantics venomState stateEquiv While
  list rich_list finite_map pred_set arithmetic pair option words

(* ==========================================================================
   1. Instruction and Block Compatibility of ircf_try_forward
   ========================================================================== *)

Theorem get_label_replace_set:
  !replace_set src_root op.
    get_label
      (case op of
         Var v => if v IN replace_set then Var src_root else op
       | _ => op) =
    get_label op
Proof
  ntac 2 gen_tac >> Cases >> rw[get_label_def]
QED

Theorem icf_inst_cfg_compat_replace_set:
  !replace_set src_root inst.
    icf_inst_cfg_compat inst
      (inst with inst_operands :=
        MAP (\op.
          case op of
            Var v => if v IN replace_set then Var src_root else op
          | _ => op)
          inst.inst_operands)
Proof
  rw[icf_inst_cfg_compat_def, icf_inst_compat_def, MAP_MAP_o,
     combinTheory.o_DEF] >>
  irule LIST_EQ >> simp[EL_MAP, get_label_replace_set]
QED

Theorem FILTER_sing_MEM[local]:
  !P l x. FILTER P l = [x] ==> MEM x l /\ P x
Proof
  rpt gen_tac >> strip_tac >>
  `MEM x (FILTER P l)` by simp[] >>
  fs[MEM_FILTER]
QED

Theorem ircf_is_ret_buf_source_auth:
  !ctx bb_insts src_root cid cidx.
    ircf_is_ret_buf_source ctx bb_insts src_root cid cidx ==>
    icf_auth_ok ctx.icf_fn_meta ctx.icf_functions ctx.icf_rma
Proof
  simp[ircf_is_ret_buf_source_def] >> rpt gen_tac >>
  Cases_on `icf_collect_aliases ctx.icf_multi_defined ctx.icf_dfg src_root` >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `LENGTH inv_sites = 1` >>
  Cases_on `inv_sites` >> simp[] >>
  Cases_on `t` >> simp[] >>
  PairCases_on `h` >> simp[] >>
  Cases_on `findi (\el. el.inst_id = h1.inst_id) bb_insts` >> simp[] >>
  strip_tac >> gvs[] >>
  drule FILTER_sing_MEM >> strip_tac >>
  gvs[icf_auth_ok_def] >> metis_tac[]
QED

Theorem ircf_try_forward_cfg_compat:
  !ctx bb copy_idx new_insts.
    ircf_try_forward ctx bb copy_idx = SOME new_insts ==>
    copy_idx < LENGTH bb.bb_instructions /\
    (EL copy_idx bb.bb_instructions).inst_opcode = MCOPY /\
    (EL copy_idx new_insts).inst_opcode = NOP /\
    icf_auth_ok ctx.icf_fn_meta ctx.icf_functions ctx.icf_rma /\
    LIST_REL icf_inst_cfg_compat bb.bb_instructions new_insts
Proof
  simp[ircf_try_forward_def] >> rpt gen_tac >> strip_tac >>
  gvs[AllCaseEqs()] >>
  drule ircf_is_ret_buf_source_auth >> strip_tac >>
  simp[LIST_REL_EL_EQN] >>
  rpt strip_tac >>
  rw[icf_inst_cfg_compat_mk_nop, icf_inst_cfg_compat_replace_set]
QED

(* ==========================================================================
   2. Block and Function Transformation Compatibility and wf Preservation
   ========================================================================== *)

Definition ircf_block_step_def:
  ircf_block_step (ctx : icf_ctx) (changed : bool, cur_bb : basic_block)
                  (i : num) =
    if i >= LENGTH cur_bb.bb_instructions then (changed, cur_bb)
    else
      let inst = EL i cur_bb.bb_instructions in
      if inst.inst_opcode <> MCOPY then (changed, cur_bb)
      else
        case ircf_try_forward ctx cur_bb i of
          NONE => (changed, cur_bb)
        | SOME new_insts =>
            (T, cur_bb with bb_instructions := new_insts)
End

Theorem ircf_block_step_cfg_compat:
  !ctx bb c0 cur_bb i c1 next_bb.
    cur_bb.bb_label = bb.bb_label /\
    LIST_REL icf_inst_cfg_compat bb.bb_instructions cur_bb.bb_instructions /\
    ircf_block_step ctx (c0, cur_bb) i = (c1, next_bb) ==>
    next_bb.bb_label = bb.bb_label /\
    LIST_REL icf_inst_cfg_compat bb.bb_instructions next_bb.bb_instructions
Proof
  rw[ircf_block_step_def] >> gvs[AllCaseEqs()] >>
  drule ircf_try_forward_cfg_compat >> strip_tac >>
  metis_tac[LIST_REL_icf_inst_cfg_compat_trans]
QED

Theorem ircf_transform_block_eq_foldl:
  !ctx fn pre post bb.
    ircf_transform_block ctx fn pre post bb =
    FOLDL
      (\(changed, live_ctx, cur_bb) i.
        case ircf_block_step live_ctx (F, cur_bb) i of
          (F, _) => (changed, live_ctx, cur_bb)
        | (T, new_bb) =>
            (T, live_ctx with icf_dfg := dfg_build_function
                  (fn with fn_blocks := pre ++ [new_bb] ++ post), new_bb))
      (F, ctx, bb) (COUNT_LIST (LENGTH bb.bb_instructions))
Proof
  rpt gen_tac >> simp[ircf_transform_block_def] >>
  AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD, ircf_block_step_def] >>
  rpt strip_tac >> rpt (CASE_TAC >> simp[])
QED

Theorem ircf_transform_block_cfg_compat:
  !ctx fn pre post bb changed new_ctx new_bb.
    ircf_transform_block ctx fn pre post bb = (changed, new_ctx, new_bb) ==>
    new_bb.bb_label = bb.bb_label /\
    LIST_REL icf_inst_cfg_compat bb.bb_instructions new_bb.bb_instructions
Proof
  rpt gen_tac >> simp[ircf_transform_block_eq_foldl] >>
  qmatch_goalsub_abbrev_tac `FOLDL fold_block (F,ctx,bb) _` >>
  `!idxs acc.
     (SND (SND acc)).bb_label = bb.bb_label /\
     LIST_REL icf_inst_cfg_compat bb.bb_instructions
       (SND (SND acc)).bb_instructions ==>
     (SND (SND (FOLDL fold_block acc idxs))).bb_label = bb.bb_label /\
     LIST_REL icf_inst_cfg_compat bb.bb_instructions
       (SND (SND (FOLDL fold_block acc idxs))).bb_instructions`
    suffices_by (strip_tac >> first_x_assum
      (qspecl_then [`COUNT_LIST (LENGTH bb.bb_instructions)`, `(F,ctx,bb)`] mp_tac) >>
      simp[] >> rpt strip_tac >> gvs[]) >>
  Induct >- simp[] >>
  rewrite_tac[FOLDL] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `fold_block acc h` mp_tac) >>
  impl_tac >- (
    PairCases_on `acc` >> fs[Abbr `fold_block`] >>
    Cases_on `ircf_block_step acc1 (F,acc2) h` >> Cases_on `q` >> simp[] >>
    metis_tac[ircf_block_step_cfg_compat]) >>
  simp[]
QED

Theorem ircf_transform_blocks_preserves_wf:
  !ctx fn pre post.
    wf_function fn ==>
    wf_function
      (fn with fn_blocks :=
        MAP (\bb. SND (SND (ircf_transform_block ctx fn pre post bb)))
          fn.fn_blocks)
Proof
  rpt strip_tac >>
  `!bb. LIST_REL icf_inst_cfg_compat bb.bb_instructions
      (SND (SND (ircf_transform_block ctx fn pre post bb))).bb_instructions` by
    (gen_tac >> Cases_on `ircf_transform_block ctx fn pre post bb` >>
     Cases_on `r` >> drule ircf_transform_block_cfg_compat >> simp[]) >>
  `!bb. (SND (SND (ircf_transform_block ctx fn pre post bb))).bb_label =
        bb.bb_label` by simp[] >>
  `!bb. bb_well_formed (SND (SND (ircf_transform_block ctx fn pre post bb))) <=>
        bb_well_formed bb` by
    metis_tac[LIST_REL_icf_inst_cfg_compat_bb_wf_succs] >>
  `!bb. bb_succs (SND (SND (ircf_transform_block ctx fn pre post bb))) =
        bb_succs bb` by
    metis_tac[LIST_REL_icf_inst_cfg_compat_bb_wf_succs] >>
  `!bb. MAP (\i. i.inst_id)
          (SND (SND (ircf_transform_block ctx fn pre post bb))).bb_instructions =
        MAP (\i. i.inst_id) bb.bb_instructions` by
    metis_tac[LIST_REL_icf_inst_cfg_compat_bb_wf_succs] >>
  fs[wf_function_def, fn_labels_def, fn_has_entry_def, fn_succs_closed_def,
     fn_inst_ids_distinct_def, MAP_MAP_o, combinTheory.o_DEF, MEM_MAP,
     PULL_EXISTS] >>
  metis_tac[]
QED

(* ==========================================================================
   3. Context-Level Transformation
   ========================================================================== *)

Theorem ircf_transform_ctx_entry[simp]:
  !ctx fn_meta rma.
    (ircf_transform_ctx fn_meta rma ctx).ctx_entry = ctx.ctx_entry
Proof
  simp[ircf_transform_ctx_def]
QED

(* ==========================================================================
   4. Concrete Non-Vacuity Witness (ircf_witness_ctx)
   ========================================================================== *)

Definition ircf_witness_callee_def:
  ircf_witness_callee : ir_function =
    (mk_raw_function "callee" [
      <| bb_label := "callee";
         bb_instructions := [
           mk_inst 10 PARAM [Lit 0w] ["%buf"];
           mk_inst 11 RETPC_PARAM [Lit 1w] ["%retpc"];
           mk_inst 12 MSTORE [Var "%buf"; Lit 42w] [];
           mk_inst 13 RET [Var "%retpc"] []
         ] |>
    ]) with fn_call_abi :=
      <| ica_has_memory_return_buffer := SOME T;
         ica_user_return_count := SOME 0 |>
End

Definition ircf_witness_main_def:
  ircf_witness_main : ir_function =
    mk_raw_function "main" [
      <| bb_label := "main";
         bb_instructions := [
           mk_inst 1 ALLOCA [Lit 32w] ["%src"];
           mk_inst 2 ALLOCA [Lit 32w] ["%dst"];
           mk_inst 3 INVOKE [Label "callee"; Var "%src"] [];
           mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] [];
           mk_inst 5 MLOAD [Var "%dst"] ["%x"];
           mk_inst 6 SSTORE [Lit 0w; Var "%x"] [];
           mk_inst 7 STOP [] []
         ] |>
    ]
End

Definition ircf_witness_ctx_def:
  ircf_witness_ctx : venom_context =
    <| ctx_functions := [ircf_witness_callee; ircf_witness_main];
       ctx_entry := SOME "main";
       ctx_global_reserved := [] |>
End

Theorem ircf_witness_main_blocks[simp]:
  ircf_witness_main.fn_blocks = [
    <| bb_label := "main";
       bb_instructions := [
         mk_inst 1 ALLOCA [Lit 32w] ["%src"];
         mk_inst 2 ALLOCA [Lit 32w] ["%dst"];
         mk_inst 3 INVOKE [Label "callee"; Var "%src"] [];
         mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] [];
         mk_inst 5 MLOAD [Var "%dst"] ["%x"];
         mk_inst 6 SSTORE [Lit 0w; Var "%x"] [];
         mk_inst 7 STOP [] []
       ] |>
  ]
Proof
  simp[ircf_witness_main_def, mk_raw_function_def]
QED

Triviality ircf_witness_multi_defined[simp]:
  icf_multi_defined_vars ircf_witness_main = {} /\
  icf_multi_defined_vars ircf_witness_callee = {}
Proof
  conj_tac >> irule icf_multi_defined_vars_ssa >> EVAL_TAC
QED

Theorem ircf_witness_main_aliases[simp]:
  icf_assign_root {}
    (dfg_build_function ircf_witness_main) {} "%dst" = SOME "%dst" /\
  icf_assign_root {}
    (dfg_build_function ircf_witness_main) {} "%src" = SOME "%src" /\
  dfg_get_def (dfg_build_function ircf_witness_main) "%dst" =
    SOME (mk_inst 2 ALLOCA [Lit 32w] ["%dst"]) /\
  dfg_get_def (dfg_build_function ircf_witness_main) "%src" =
    SOME (mk_inst 1 ALLOCA [Lit 32w] ["%src"]) /\
  icf_collect_aliases {}
    (dfg_build_function ircf_witness_main) "%dst" = SOME {"%dst"} /\
  icf_collect_aliases {}
    (dfg_build_function ircf_witness_main) "%src" = SOME {"%src"} /\
  icf_use_positions (dfg_build_function ircf_witness_main) "%src" =
    [(mk_inst 3 INVOKE [Label "callee"; Var "%src"] [], 1);
     (mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] [], 1)] /\
  icf_use_positions (dfg_build_function ircf_witness_main) "%dst" =
    [(mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] [], 0);
     (mk_inst 5 MLOAD [Var "%dst"] ["%x"], 0)] /\
  icf_invoke_has_ret_buf (icf_fn_meta_of ircf_witness_ctx)
    ircf_witness_ctx.ctx_functions
    (mk_inst 3 INVOKE [Label "callee"; Var "%src"] []) = T
Proof
  rpt conj_tac
  >- EVAL_TAC
  >- EVAL_TAC
  >- EVAL_TAC
  >- EVAL_TAC
  >- (irule icf_collect_aliases_no_assign >> EVAL_TAC)
  >- (irule icf_collect_aliases_no_assign >> EVAL_TAC)
  >- EVAL_TAC
  >- EVAL_TAC
  >- EVAL_TAC
QED

Theorem ircf_witness_try_forward_3[simp]:
  ircf_try_forward
    (icf_build_ctx (icf_fn_meta_of ircf_witness_ctx)
       ircf_witness_ctx.ctx_functions
       (readonly_mem_analyze ircf_witness_ctx)
       ircf_witness_main)
    <| bb_label := "main";
       bb_instructions := [
         mk_inst 1 ALLOCA [Lit 32w] ["%src"];
         mk_inst 2 ALLOCA [Lit 32w] ["%dst"];
         mk_inst 3 INVOKE [Label "callee"; Var "%src"] [];
         mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] [];
         mk_inst 5 MLOAD [Var "%dst"] ["%x"];
         mk_inst 6 SSTORE [Lit 0w; Var "%x"] [];
         mk_inst 7 STOP [] []
       ] |>
    3 =
  SOME [
    mk_inst 1 ALLOCA [Lit 32w] ["%src"];
    mk_inst 2 ALLOCA [Lit 32w] ["%dst"];
    mk_inst 3 INVOKE [Label "callee"; Var "%src"] [];
    mk_nop_inst (mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] []);
    mk_inst 5 MLOAD [Var "%src"] ["%x"];
    mk_inst 6 SSTORE [Lit 0w; Var "%x"] [];
    mk_inst 7 STOP [] []
  ]
Proof
  `dimindex (:256) = 256` by CONV_TAC fcpLib.INDEX_CONV >>
  simp[ircf_try_forward_def, icf_build_ctx_def,
       ircf_is_ret_buf_source_def, icf_is_alloca_def,
       icf_matches_alloca_size_def, icf_is_assign_output_use_def,
       is_mem_addr_position_def, findi_def, INDEX_FIND_def,
       rich_listTheory.COUNT_LIST_def] >>
  simp[mk_inst_def, wordsTheory.dimword_def]
QED

Theorem ircf_witness_wf:
  o1_ctx_shape ircf_witness_ctx /\
  EVERY wf_ssa ircf_witness_ctx.ctx_functions /\
  EVERY ircf_no_dst_write_alias ircf_witness_ctx.ctx_functions
Proof
  rpt conj_tac
  >- (simp[o1_ctx_shape_def] >> rpt conj_tac
      >- EVAL_TAC
      >- EVAL_TAC
      >- (simp[ircf_witness_ctx_def] >> conj_tac
          >- (irule single_block_o1_fn_shape >>
              simp[ircf_witness_callee_def, mk_raw_function_def] >> EVAL_TAC)
          >- (irule single_block_o1_fn_shape >>
              simp[ircf_witness_main_def, mk_raw_function_def] >> EVAL_TAC)))
  >- (simp[ircf_witness_ctx_def] >> conj_tac
      >- (irule single_block_wf_ssa >>
           simp[ircf_witness_callee_def, mk_raw_function_def] >> EVAL_TAC)
      >- (irule single_block_wf_ssa >>
          simp[ircf_witness_main_def, mk_raw_function_def] >> EVAL_TAC))
  >- (simp[ircf_witness_ctx_def, ircf_no_dst_write_alias_def] >>
      conj_tac
      >- (rw[ircf_witness_callee_def, mk_raw_function_def, mk_inst_def] >> gvs[])
      >- (rw[mk_inst_def] >> gvs[mem_write_ops_def]))
QED

Theorem ircf_block_step_non_mcopy[simp]:
  i < LENGTH cur_bb.bb_instructions /\
  (EL i cur_bb.bb_instructions).inst_opcode <> MCOPY ==>
  ircf_block_step ctx (changed, cur_bb) i = (changed, cur_bb)
Proof
  rw[ircf_block_step_def]
QED

Theorem ircf_block_step_mcopy[simp]:
  i < LENGTH cur_bb.bb_instructions /\
  (EL i cur_bb.bb_instructions).inst_opcode = MCOPY ==>
  ircf_block_step ctx (changed, cur_bb) i =
    case ircf_try_forward ctx cur_bb i of
      NONE => (changed, cur_bb)
    | SOME new_insts =>
        (T, cur_bb with bb_instructions := new_insts)
Proof
  rw[ircf_block_step_def]
QED

Theorem ircf_witness_forwards:
  ircf_transform_function
    (icf_fn_meta_of ircf_witness_ctx)
    ircf_witness_ctx.ctx_functions
    (readonly_mem_analyze ircf_witness_ctx)
    ircf_witness_main <> ircf_witness_main /\
  EVERY (\bb. EVERY (\i. i.inst_opcode <> MCOPY) bb.bb_instructions)
    (ircf_transform_function
      (icf_fn_meta_of ircf_witness_ctx)
      ircf_witness_ctx.ctx_functions
      (readonly_mem_analyze ircf_witness_ctx)
      ircf_witness_main).fn_blocks
Proof
  `COUNT_LIST 1 = [0]` by EVAL_TAC >>
  `COUNT_LIST 7 = [0; 1; 2; 3; 4; 5; 6]` by EVAL_TAC >>
  simp[ircf_transform_function_def, pairTheory.UNCURRY, LET_THM] >>
  simp[ircf_transform_block_eq_foldl,
       mk_nop_inst_def] >>
  simp[ircf_witness_main_def, mk_raw_function_def, mk_inst_def]
QED


Theorem ircf_witness_run_no_error[local]:
  !e. run_blocks 3 ircf_witness_ctx ircf_witness_main
        (init_venom_state "main") <> Error e
Proof
      simp[Once run_blocks_def, ircf_witness_main_def,
            mk_raw_function_def, lookup_block_def, eval_phis_def,
            phi_prefix_length_def, mk_inst_def, init_venom_state_def,
            FIND_thm, Once run_block_non_phis_def] >>
      simp[get_instruction_def, step_inst_def, step_inst_base_opcode_eqs,
           exec_alloca_def, eval_operand_def, update_var_def,
           is_terminator_def] >>
      simp[Once run_block_non_phis_def, get_instruction_def,
           step_inst_def, step_inst_base_opcode_eqs, exec_alloca_def,
           eval_operand_def, update_var_def, is_terminator_def,
           FLOOKUP_UPDATE] >>
      simp[Once run_block_non_phis_def, get_instruction_def,
           step_inst_def, decode_invoke_def, lookup_function_def,
           ircf_witness_ctx_def, ircf_witness_callee_def,
           mk_raw_function_def, FIND_thm, eval_operands_def,
           eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
           setup_callee_def] >>
      simp[Once run_blocks_def, lookup_block_def, FIND_thm,
           eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
      simp[Once run_block_non_phis_def, get_instruction_def,
           step_inst_def, step_inst_base_opcode_eqs, mk_inst_def,
           update_var_def, is_terminator_def] >>
      simp[Once run_block_non_phis_def, get_instruction_def,
           step_inst_def, step_inst_base_opcode_eqs, update_var_def,
           is_terminator_def] >>
      simp[Once run_block_non_phis_def, get_instruction_def,
           step_inst_def, step_inst_base_opcode_eqs, eval_operand_def,
           lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
      simp[exec_write2_def, eval_operand_def, lookup_var_def,
           FLOOKUP_UPDATE, mstore_def] >>
      qmatch_goalsub_abbrev_tac `word_to_bytes _ T` >>
      simp[Once run_block_non_phis_def, get_instruction_def] >>
      simp[step_inst_def, step_inst_base_opcode_eqs, eval_operands_def,
           eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
      simp[bind_outputs_def, merge_callee_state_def, is_terminator_def] >>
      simp[Once run_block_non_phis_def, get_instruction_def] >>
      simp[step_inst_def, step_inst_base_opcode_eqs, eval_operand_def,
           lookup_var_def, FLOOKUP_UPDATE, eval_operands_def,
           write_memory_def, read_memory_def, is_terminator_def] >>
      simp[mcopy_def, write_memory_def, read_memory_def] >>
      simp[Once run_block_non_phis_def, get_instruction_def] >>
      simp[step_inst_def, step_inst_base_opcode_eqs, exec_pure1_def,
           eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
           update_var_def, is_terminator_def] >>
      simp[exec_read1_def, write_memory_with_expansion_def,
           eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
           update_var_def] >>
      simp[Once run_block_non_phis_def, get_instruction_def] >>
      qpat_abbrev_tac `value = mload _ _` >>
      simp[step_inst_def, step_inst_base_opcode_eqs, exec_write2_def,
           eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
      simp[empty_call_context_def, sstore_def, is_terminator_def] >>
      simp[Once run_block_non_phis_def, get_instruction_def] >>
      simp[step_inst_def, step_inst_base_opcode_eqs, halt_state_def,
           is_terminator_def]
QED

Theorem ircf_witness_no_dalloca[local]:
  ~ctx_has_dalloca ircf_witness_ctx
Proof
  EVAL_TAC
QED

Triviality ircf_witness_main_no_decode_stop:
  ~decode_stop G tn ircf_witness_main s
Proof
  irule decodeStopReachTheory.decode_stop_without_assert >>
  simp[ircf_witness_main_def, mk_raw_function_def, mk_inst_def]
QED

Triviality ircf_witness_callee_no_decode_stop:
  ~decode_stop G tn ircf_witness_callee s
Proof
  irule decodeStopReachTheory.decode_stop_without_assert >>
  simp[ircf_witness_callee_def, mk_raw_function_def, mk_inst_def]
QED

Theorem ircf_witness_safe_entry:
  ?vs. vs.vs_allocas = FEMPTY /\ ~vs.vs_halted /\
    (!fuel. ptr_safe_blocks
      (<| d_stor := K (K UNIV); d_trans := K (K UNIV);
          d_imm := K UNIV; d_ret := K UNIV |>)
      0 fuel ircf_witness_ctx ircf_witness_main [] FEMPTY entry_taint
      (vs with <| vs_prev_bb := NONE; vs_current_bb := "main";
                   vs_inst_idx := 0 |>))
Proof
  assume_tac (GEN_ALL (SIMP_RULE (srw_ss())
    [ircf_witness_main_def, mk_raw_function_def, mk_inst_def]
    ircf_witness_main_no_decode_stop)) >>
  assume_tac (GEN_ALL (SIMP_RULE (srw_ss())
    [ircf_witness_callee_def, mk_raw_function_def, mk_inst_def]
    ircf_witness_callee_no_decode_stop)) >>
  `lookup_function "callee" ircf_witness_ctx.ctx_functions =
    SOME ircf_witness_callee` by
    simp[lookup_function_def, FIND_thm, ircf_witness_ctx_def,
         ircf_witness_callee_def, ircf_witness_main_def,
         mk_raw_function_def] >>
  qexists_tac `init_venom_state "main"` >>
  simp[init_venom_state_def] >>
  rewrite_tac[GSYM init_venom_state_def] >>
  irule ptr_safe_blocks_all_fuel >> qexists_tac `3` >>
  conj_tac >- simp[ircf_witness_run_no_error] >>
  simp[ircf_witness_no_dalloca] >>
  simp[Once ptr_safe_blocks_def, ircf_witness_main_def,
       mk_raw_function_def, lookup_block_def, eval_phis_def,
       phi_prefix_length_def, mk_inst_def, init_venom_state_def,
       FIND_thm] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  conj_tac
  >- (simp[ptr_safe_step_def, ptr_inst_ok_def, ircf_witness_no_dalloca] >>
      simp[access_ok_def, taint_ok_def, allocas_from_def, entry_taint_def,
           op_taint_def, codegenRelTheory.source_memory_write_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def] >>
      simp[step_inst_def, step_inst_base_opcode_eqs, exec_alloca_def,
           eval_operand_def, update_var_def]) >>
  simp[step_inst_def, step_inst_base_opcode_eqs, exec_alloca_def,
       eval_operand_def, update_var_def, is_terminator_def] >>
  simp[ghost_step_def, step_inst_def, step_inst_base_opcode_eqs,
       exec_alloca_def, eval_operand_def, update_var_def,
       step_prov_def, set_prov_def, out_prov_def, step_taint_def,
       FLOOKUP_UPDATE, mem_taint_def, set_var_taint_def, out_taint_def,
       store_taint_def, adopt_reset_def, imm_taint_def, entry_taint_def] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  simp[new_site_bytes_def, FLOOKUP_UPDATE, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def,
       written_taint_def, range_bytes_def] >>
  conj_tac
  >- (simp[ircf_witness_no_dalloca, ptr_safe_step_def, ptr_inst_ok_def] >>
      simp[access_ok_def, taint_ok_def, allocas_from_def, op_taint_def,
           codegenRelTheory.source_memory_write_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def] >>
      simp[step_inst_def, step_inst_base_opcode_eqs, exec_alloca_def,
           eval_operand_def, update_var_def, FLOOKUP_UPDATE]) >>
  simp[step_inst_def, step_inst_base_opcode_eqs, exec_alloca_def,
       eval_operand_def, update_var_def, is_terminator_def, FLOOKUP_UPDATE] >>
  simp[ghost_step_def, step_inst_def, step_inst_base_opcode_eqs,
       exec_alloca_def, eval_operand_def, update_var_def, FLOOKUP_UPDATE,
       step_prov_def, set_prov_def, out_prov_def, step_taint_def,
       mem_taint_def, set_var_taint_def, out_taint_def,
       store_taint_def, adopt_reset_def, imm_taint_def] >>
  simp[new_site_bytes_def, FLOOKUP_UPDATE, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def,
       written_taint_def, range_bytes_def] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  conj_tac >- suspend "callee_safe" >>
  suspend "caller_rest"
QED

Resume ircf_witness_safe_entry[callee_safe]:
  simp[ptr_safe_step_def] >>
  conj_tac
  >- (simp[ptr_inst_ok_def, ircf_witness_no_dalloca,
          access_ok_def, taint_ok_def, allocas_from_def,
          codegenRelTheory.source_memory_write_ranges_def,
          contextCodegenRelTheory.source_memory_read_ranges_def,
          FLOOKUP_UPDATE] >>
      rpt strip_tac >> Cases_on `op` >>
      simp[op_taint_def, FLOOKUP_UPDATE] >> rpt IF_CASES_TAC >> simp[]) >>
  asm_simp_tac (srw_ss()) [decode_invoke_def,
       ircf_witness_callee_def, mk_raw_function_def, FIND_thm,
       eval_operands_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
       setup_callee_def, op_prov_def] >>
  simp[Once ptr_safe_blocks_def, lookup_block_def, FIND_thm,
       eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  rewrite_tac[GSYM ircf_witness_callee_def, GSYM ircf_witness_ctx_def] >>
  conj_tac
  >- (simp[ptr_safe_step_def, ptr_inst_ok_def, ircf_witness_no_dalloca] >>
      simp[access_ok_def, taint_ok_def, allocas_from_def,
           op_taint_def, codegenRelTheory.source_memory_write_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def] >>
      simp[step_inst_def, step_inst_base_opcode_eqs, update_var_def,
           allocas_below_fmp_def]) >>
  simp[step_inst_def, step_inst_base_opcode_eqs, update_var_def, is_terminator_def] >>
  simp[ghost_step_def] >>
  simp[step_inst_non_invoke] >>
  simp[step_inst_base_opcode_eqs] >>
  simp[update_var_def] >>
  simp[step_prov_def, set_prov_def, out_prov_def, step_taint_def] >>
  simp[mem_taint_def, set_var_taint_def, out_taint_def, store_taint_def,
       adopt_reset_def, imm_taint_def] >>
  simp[new_site_bytes_def, FLOOKUP_UPDATE, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def,
       written_taint_def, range_bytes_def] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  simp[eval_operand_def] >>
  conj_tac
  >- (simp[ptr_safe_step_def, ptr_inst_ok_def] >>
      simp[access_ok_def, taint_ok_def, allocas_from_def, op_taint_def,
           codegenRelTheory.source_memory_write_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def] >>
      simp[step_inst_def, step_inst_base_opcode_eqs, update_var_def,
           allocas_below_fmp_def]) >>
  simp[step_inst_def, step_inst_base_opcode_eqs, update_var_def, is_terminator_def] >>
  simp[ghost_step_def] >>
  simp[step_inst_non_invoke] >>
  simp[step_inst_base_opcode_eqs] >>
  simp[update_var_def] >>
  simp[step_prov_def, set_prov_def, out_prov_def, step_taint_def] >>
  simp[mem_taint_def, set_var_taint_def, out_taint_def, store_taint_def,
       adopt_reset_def, imm_taint_def] >>
  simp[new_site_bytes_def, FLOOKUP_UPDATE, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def,
       written_taint_def, range_bytes_def, eval_operand_def] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  conj_tac
  >- (simp[ptr_safe_step_def, ptr_inst_ok_def] >>
      simp[access_ok_def, taint_ok_def, allocas_from_def, op_taint_def,
           codegenRelTheory.source_memory_write_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def,
           codegenRelTheory.fixed_source_write_range_def,
           eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
           mem_write_ops_def] >>
      simp[allocas_below_fmp_def] >>
      rpt strip_tac >> Cases_on `op` >> simp[] >>
      rpt IF_CASES_TAC >> gvs[]) >>
  simp[step_inst_def, step_inst_base_opcode_eqs, exec_write2_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  qpat_abbrev_tac `stored = mstore _ _ _` >>
  simp[ghost_step_def] >>
  simp[step_inst_non_invoke] >>
  simp[step_inst_base_opcode_eqs] >>
  simp[exec_write2_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  simp[step_prov_def, set_prov_def, out_prov_def, step_taint_def] >>
  simp[mem_taint_def, set_var_taint_def, out_taint_def, store_taint_def,
       adopt_reset_def, imm_taint_def] >>
  simp[new_site_bytes_def, FLOOKUP_UPDATE, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def,
       codegenRelTheory.fixed_source_write_range_def,
       written_taint_def, range_bytes_def, eval_operand_def, lookup_var_def] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  simp[Abbr `stored`, mstore_def] >>
  conj_tac
  >- (simp[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def,
           taint_ok_def, allocas_from_def, allocas_below_fmp_def,
           codegenRelTheory.source_memory_write_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def,
           op_taint_def, FLOOKUP_UPDATE] >>
      rpt strip_tac >> Cases_on `op` >> simp[] >>
      rpt IF_CASES_TAC >> gvs[]) >>
  simp[step_inst_def, step_inst_base_opcode_eqs, eval_operands_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE]
QED

Resume ircf_witness_safe_entry[caller_rest]:
  asm_simp_tac (srw_ss()) [step_inst_def, decode_invoke_def,
       ircf_witness_callee_def,
       mk_raw_function_def, FIND_thm, eval_operands_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, setup_callee_def] >>
  simp[Once run_blocks_def, lookup_block_def, FIND_thm,
       eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def] >>
  simp[step_inst_def, step_inst_base_opcode_eqs] >>
  simp[update_var_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def] >>
  simp[step_inst_def, step_inst_base_opcode_eqs] >>
  simp[update_var_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def] >>
  simp[step_inst_def, step_inst_base_opcode_eqs] >>
  simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  simp[exec_write2_def, eval_operand_def, lookup_var_def,
       FLOOKUP_UPDATE, mstore_def] >>
  qmatch_goalsub_abbrev_tac `word_to_bytes _ T` >>
  simp[Once run_block_non_phis_def, get_instruction_def] >>
  simp[step_inst_def, step_inst_base_opcode_eqs, eval_operands_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  simp[bind_outputs_def, merge_callee_state_def, is_terminator_def] >>
  asm_simp_tac (srw_ss()) [ghost_step_def, decode_invoke_def,
       ircf_witness_callee_def, mk_raw_function_def,
       FIND_thm, eval_operands_def, eval_operand_def, lookup_var_def,
       FLOOKUP_UPDATE, setup_callee_def, op_prov_def] >>
  simp[Once ghost_blocks_def, lookup_block_def, FIND_thm,
       eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
  simp[Once ghost_block_def, get_instruction_def,
       step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  simp[step_inst_def, step_inst_base_opcode_eqs, update_var_def, is_terminator_def] >>
  simp[ghost_step_def] >>
  simp[step_inst_def, step_inst_base_opcode_eqs, update_var_def] >>
  simp[step_prov_def, set_prov_def, out_prov_def, step_taint_def] >>
  simp[mem_taint_def, set_var_taint_def, out_taint_def, store_taint_def,
       adopt_reset_def, imm_taint_def] >>
  simp[new_site_bytes_def, FLOOKUP_UPDATE, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def,
       written_taint_def, range_bytes_def] >>
  simp[Once ghost_block_def, get_instruction_def,
       step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  simp[step_inst_def, step_inst_base_opcode_eqs, update_var_def, is_terminator_def] >>
  simp[ghost_step_def] >>
  simp[step_inst_def, step_inst_base_opcode_eqs, update_var_def] >>
  simp[step_prov_def, set_prov_def, out_prov_def, step_taint_def] >>
  simp[mem_taint_def, set_var_taint_def, out_taint_def, store_taint_def,
       adopt_reset_def, imm_taint_def] >>
  simp[new_site_bytes_def, FLOOKUP_UPDATE, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def,
       written_taint_def, range_bytes_def, eval_operand_def] >>
  simp[Once ghost_block_def, get_instruction_def,
       step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  simp[step_inst_def, step_inst_base_opcode_eqs, exec_write2_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  simp[ghost_step_def] >>
  simp[step_inst_non_invoke] >>
  simp[step_inst_base_opcode_eqs] >>
  simp[exec_write2_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  simp[step_prov_def, set_prov_def, out_prov_def, step_taint_def] >>
  simp[mem_taint_def, set_var_taint_def, out_taint_def, store_taint_def,
       adopt_reset_def, imm_taint_def] >>
  simp[new_site_bytes_def, FLOOKUP_UPDATE, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def,
       codegenRelTheory.fixed_source_write_range_def,
       written_taint_def, range_bytes_def, eval_operand_def, lookup_var_def] >>
  simp[mstore_def] >>
  simp[Once ghost_block_def, get_instruction_def,
       step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  simp[step_inst_def, step_inst_base_opcode_eqs, eval_operands_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  simp[op_taint_def] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  conj_tac
  >- (simp[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def,
           taint_ok_def, allocas_from_def, allocas_below_fmp_def,
           codegenRelTheory.source_memory_write_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def,
           codegenRelTheory.fixed_source_write_range_def,
           eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, op_taint_def,
           mem_write_ops_def] >>
      simp[codegenRelTheory.sized_source_write_range_def, mem_read_ops_def,
           eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, op_prov_def] >>
      conj_tac
      >- (rpt strip_tac >> Cases_on `op` >> simp[] >>
          rpt IF_CASES_TAC >> gvs[]) >> EVAL_TAC) >>
  simp[step_inst_def, step_inst_base_opcode_eqs, eval_operand_def,
       lookup_var_def, FLOOKUP_UPDATE, eval_operands_def,
       is_terminator_def] >>
  simp[ghost_step_def] >>
  simp[step_inst_non_invoke] >>
  simp[step_inst_base_opcode_eqs] >>
  simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, eval_operands_def] >>
  simp[step_prov_def, set_prov_def, out_prov_def, step_taint_def] >>
  simp[mem_taint_def, set_var_taint_def, out_taint_def, store_taint_def,
       adopt_reset_def, imm_taint_def] >>
  simp[new_site_bytes_def, FLOOKUP_UPDATE, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def,
       codegenRelTheory.sized_source_write_range_def,
       written_taint_def, range_bytes_def, eval_operand_def, lookup_var_def] >>
  simp[mcopy_def, write_memory_def, read_memory_def] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  simp[write_memory_with_expansion_def] >>
  conj_tac
  >- (simp[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def,
           taint_ok_def, allocas_from_def, allocas_below_fmp_def,
           codegenRelTheory.source_memory_write_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def,
           codegenRelTheory.fixed_source_write_range_def,
           eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, op_taint_def,
           mem_write_ops_def, mem_read_ops_def, op_prov_def] >> EVAL_TAC) >>
  simp[step_inst_def, step_inst_base_opcode_eqs, exec_read1_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
       update_var_def, is_terminator_def] >>
  qpat_abbrev_tac `value = mload _ _` >>
  simp[ghost_step_def] >>
  simp[step_inst_non_invoke] >>
  simp[step_inst_base_opcode_eqs] >>
  simp[exec_read1_def, eval_operand_def, lookup_var_def,
       FLOOKUP_UPDATE, update_var_def] >>
  simp[step_prov_def, set_prov_def, out_prov_def, step_taint_def] >>
  simp[mem_taint_def, set_var_taint_def, out_taint_def, store_taint_def,
       adopt_reset_def, imm_taint_def] >>
  simp[new_site_bytes_def, FLOOKUP_UPDATE, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def,
       written_taint_def, range_bytes_def, eval_operand_def, lookup_var_def] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  conj_tac
  >- (simp[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def,
           taint_ok_def, allocas_from_def, allocas_below_fmp_def,
           codegenRelTheory.source_memory_write_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def,
           eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, op_taint_def,
           mem_write_ops_def, mem_read_ops_def, op_prov_def] >>
      conj_tac
      >- (rpt strip_tac >> gvs[] ) >>
      qpat_x_assum `Abbrev _` kall_tac >> EVAL_TAC) >>
  simp[step_inst_def, step_inst_base_opcode_eqs, exec_write2_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
       empty_call_context_def, sstore_def, is_terminator_def] >>
  simp[Once ptr_safe_block_def, get_instruction_def, ircf_witness_main_no_decode_stop, ircf_witness_callee_no_decode_stop] >>
  asm_simp_tac bool_ss [] >>
  conj_tac
  >- (simp[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def,
           taint_ok_def, allocas_from_def,
           codegenRelTheory.source_memory_write_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def] >>
      qpat_x_assum `Abbrev _` kall_tac >> EVAL_TAC) >>
  simp[step_inst_def, step_inst_base_opcode_eqs, halt_state_def]
QED

Finalise ircf_witness_safe_entry
Theorem ircf_witness_ptr_static:
  EVERY (fn_ptr_ok (\nm. if nm = "callee" then {0} else {}))
    ircf_witness_ctx.ctx_functions /\
  EVERY (\f. fn_ptr_ok (\nm. if nm = "callee" then {0} else {})
    (reachable_fn f)) ircf_witness_ctx.ctx_functions /\
  EVERY (\f. ALL_DISTINCT (fn_labels f)) ircf_witness_ctx.ctx_functions
Proof
  `reachable_fn ircf_witness_callee = fn_reachable_blocks ircf_witness_callee` by
    (sym_tac >> irule fn_reachable_blocks_reachable_fn >> EVAL_TAC) >>
  `reachable_fn ircf_witness_main = fn_reachable_blocks ircf_witness_main` by
    (sym_tac >> irule fn_reachable_blocks_reachable_fn >> EVAL_TAC) >>
  ` (\nm:string. if nm = "callee" then {0:num} else {}) =
    (\nm. set (if nm = "callee" then [0] else []))` by
    (simp[FUN_EQ_THM] >> gen_tac >> IF_CASES_TAC >> simp[]) >>
  pop_assum SUBST1_TAC >>
  simp[ircf_witness_ctx_def] >> rpt conj_tac
  >- (match_mp_tac (BETA_RULE (Q.SPEC `\nm. if nm = "callee" then [0] else []` fn_ptr_ok_check_sound)) >> EVAL_TAC >> simp[])
  >- (match_mp_tac (BETA_RULE (Q.SPEC `\nm. if nm = "callee" then [0] else []` fn_ptr_ok_check_sound)) >> EVAL_TAC >> simp[])
  >- (match_mp_tac (BETA_RULE (Q.SPEC `\nm. if nm = "callee" then [0] else []` fn_ptr_ok_check_sound)) >> EVAL_TAC >> simp[])
  >- (match_mp_tac (BETA_RULE (Q.SPEC `\nm. if nm = "callee" then [0] else []` fn_ptr_ok_check_sound)) >> EVAL_TAC >> simp[])
  >- EVAL_TAC
  >- EVAL_TAC
QED

(* Every premise of ircf_pass_correct holds on ircf_witness_ctx, and the pass
   changes it.  D treats every storage, transient, immutable and return-data
   byte as dead, as o1_pipeline_correct instantiates it. *)
Theorem ircf_pass_correct_nonvacuity:
  ?D lo vs.
    o1_ctx_shape ircf_witness_ctx /\
    EVERY wf_ssa ircf_witness_ctx.ctx_functions /\
    EVERY ircf_no_dst_write_alias ircf_witness_ctx.ctx_functions /\
    ptr_discipline lo ircf_witness_ctx vs /\ vs.vs_allocas = FEMPTY /\
    ~vs.vs_halted /\ ~ctx_has_dalloca ircf_witness_ctx /\
    taint_within D ircf_witness_ctx vs /\ dead_wf D /\
    ircf_transform_ctx (icf_fn_meta_of ircf_witness_ctx)
      (readonly_mem_analyze ircf_witness_ctx) ircf_witness_ctx <>
    ircf_witness_ctx
Proof
  qx_choose_then `vs` strip_assume_tac ircf_witness_safe_entry >>
  qexistsl_tac
    [`<| d_stor := K (K UNIV); d_trans := K (K UNIV);
         d_imm := K UNIV; d_ret := K UNIV |>`, `0`, `vs`] >>
  simp[ircf_witness_wf, ircf_witness_no_dalloca, dead_wf_def] >>
  `ptr_discipline 0 ircf_witness_ctx vs /\
   taint_within
     (<| d_stor := K (K UNIV); d_trans := K (K UNIV);
         d_imm := K UNIV; d_ret := K UNIV |>) ircf_witness_ctx vs` by
    (irule ptr_safe_ptr_discipline >>
     simp[] >> conj_tac
     >- (qexistsl_tac [`ircf_witness_main`, `"main"`, `"main"`] >>
         simp[] >> EVAL_TAC) >>
     metis_tac[ircf_witness_ptr_static]) >>
  simp[] >>
  strip_tac >>
  qpat_x_assum `ircf_transform_ctx _ _ _ = _`
    (mp_tac o Q.AP_TERM `\ctx. EL 1 ctx.ctx_functions`) >>
  simp[ircf_transform_ctx_def, ircf_witness_ctx_def] >>
  mp_tac ircf_witness_forwards >> simp[ircf_witness_ctx_def]
QED
