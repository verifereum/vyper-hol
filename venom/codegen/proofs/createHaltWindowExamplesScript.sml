Theory createHaltWindowExamples
Ancestors
  createHaltWindowStatements createHaltDefs dftCreateHaltBlockProbe
  codegen asmSem symbolResolve stackOpSim venomCompilerTypes finite_map words byte rich_list
  fnFramePrefix fmpWfDefs staticLayoutWf venomWf codegenReadyCompute
  venomState venomExecSemantics decodeAbortDefs contextCodegenRel
  fnBlockBodySteps stackPlanGen fnPlanLineage unitShapeDefs
  frameRel fnBlockPlanStatic fnPlanPlaceRevertPostamble venomInst
Libs
  wordsLib

Definition window_example_policy_def:
  window_example_policy = <|
    rpol_target := all_capabilities;
    rpol_frontend_dispatch := Linear;
    rpol_final_assembly := FAP_Preserve
  |>
End

Definition window_example_unit_def:
  window_example_unit insts = <|
    cu_context := probe_ctx (dft_fn (probe_fn insts) with <|
      fn_eom := SOME 128;
      fn_fmp_signature := SOME <|fms_has_fmp_param := F; fms_publishes := F|>
    |>);
    cu_data_segment := []
  |>
End

Definition window_example_asm_state_def:
  window_example_asm_state vst = <|
    as_stack := []; as_memory := vst.vs_memory;
    as_accounts := vst.vs_accounts; as_transient := vst.vs_transient;
    as_returndata := vst.vs_returndata; as_logs := vst.vs_logs; as_pc := 0;
    as_call_ctx := vst.vs_call_ctx; as_tx_ctx := vst.vs_tx_ctx;
    as_block_ctx := vst.vs_block_ctx; as_code := vst.vs_code;
    as_prev_hashes := vst.vs_prev_hashes; as_outcomes := vst.vs_outcomes;
    as_requests := vst.vs_requests; as_pending_deletions := vst.vs_pending_deletions;
    as_gas_readings := vst.vs_gas_readings
  |>
End

val d_unit = “window_example_unit probe_d”;
val d_plan = “THE (generate_context_plan (^d_unit).cu_context)”;
val d_codegen = save_thm ("window_d_codegen",
  EVAL “codegen_assembly window_example_policy ^d_unit”);
val d_prog = optionSyntax.dest_some (rhs (concl d_codegen));
val d_lo = rhs (concl (EVAL “SND (compute_label_offsets ^d_prog)”));
val d_o2pc = rhs (concl (EVAL “build_offset_to_pc ^d_prog”));

val d_asm = “window_example_asm_state (probe_initial F)”;

Theorem window_d_layout:
  ((^d_plan).cp_initial_fmp,
   MAP (\r. (r.sr_spill_base,r.sr_spill_end)) (^d_plan).cp_regions)
  = (0,[(128,128)])
Proof
  EVAL_TAC
QED

Triviality window_word_of_zero_bytes:
  word_of_bytes be addr (REPLICATE n (0w:word8)) = (0w:256 word)
Proof
  qid_spec_tac ‘addr’ >> Induct_on ‘n’ >>
  simp[word_of_bytes_def, REPLICATE, set_byte_def, word_slice_alt_zero,
       w2w_0, WORD_OR_CLAUSES, ZERO_SHIFT]
QED

Triviality window_push_bytes:
  (word_of_bytes F (0w:256 word) [1w] = 1w) /\
  (word_of_bytes F (0w:256 word) [32w] = 32w) /\
  (word_of_bytes F (0w:256 word) [64w] = 64w) /\
  (word_of_bytes F (0w:256 word) [] = 0w)
Proof
  simp[word_of_bytes_def, set_byte_def, word_slice_alt_zero] >> EVAL_TAC
QED

fun asm_example_steps prog lo o2pc initial count =
  let
    val read_zeros = “word_of_bytes T (0w:256 word) (REPLICATE 32 (0w:word8))”;
    val zeros = REWRITE_RULE [EVAL “REPLICATE 32 (0w:word8)”]
      (REWR_CONV window_word_of_zero_bytes read_zeros);
    val step_eval = computeLib.RESTR_EVAL_CONV [“word_of_bytes”]
      THENC REWRITE_CONV [zeros, window_push_bytes, WORD_OR_CLAUSES, WORD_MULT_CLAUSES];
    fun loop n th =
      if n = count then th else
        let
          val index = numSyntax.term_of_int n
          val split = SPECL [lo,o2pc,prog,index,“1:num”,initial] asm_steps_add
          val next = REWRITE_RULE [th, asm_result_case_def] split
        in
          loop (n + 1)
            (CONV_RULE (LAND_CONV (RATOR_CONV (RAND_CONV EVAL)) THENC RAND_CONV step_eval) next)
        end
  in
    loop 0 (EVAL “asm_steps ^lo ^o2pc ^prog 0 ^initial”)
  end;

val d_exit = asm_example_steps d_prog d_lo d_o2pc d_asm 19;

Theorem window_d_compiled_exit:
  (case asm_steps ^d_lo ^d_o2pc ^d_prog 19 ^d_asm of
     AsmRevert out => SOME out.as_requests
   | _ => NONE) = SOME []
Proof
  rewrite_tac[d_exit] >> EVAL_TAC
QED

Definition window_invalid_example_def:
  window_invalid_example =
    [mk_inst 0 MLOAD [Lit 64w] ["word"];
     mk_inst 1 ASSERT_UNREACHABLE [Var "word"] [];
     mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"];
     mk_inst 3 STOP [] []]
End

val invalid_unit = “window_example_unit window_invalid_example”;
val invalid_codegen = save_thm ("window_invalid_codegen",
  EVAL “codegen_assembly window_example_policy ^invalid_unit”);
val invalid_prog = optionSyntax.dest_some (rhs (concl invalid_codegen));
val invalid_ctx = “(^invalid_unit).cu_context”;
val invalid_fn = “HD (^invalid_ctx).ctx_functions”;
val invalid_bb = “HD (^invalid_fn).fn_blocks”;
val invalid_plan = “THE (generate_context_plan ^invalid_ctx)”;
val invalid_lo = rhs (concl (EVAL “SND (compute_label_offsets ^invalid_prog)”));
val invalid_o2pc = rhs (concl (EVAL “build_offset_to_pc ^invalid_prog”));

Definition window_example_entry_def:
  window_example_entry cp lo vst =
    vst with <|
      vs_initial_fmp := n2w cp.cp_initial_fmp;
      vs_fmp := n2w cp.cp_initial_fmp;
      vs_call_entry_fmp := n2w cp.cp_initial_fmp;
      vs_labels := FMAP_MAP2 (\(l,off). n2w off) lo
    |>
End

val invalid_venom = “window_example_entry ^invalid_plan ^invalid_lo (probe_initial F)”;
val invalid_asm = “window_example_asm_state (probe_initial F) with as_pc := 1”;
val invalid_step = “asm_steps ^invalid_lo ^invalid_o2pc ^invalid_prog”;
val invalid_run = “create_halt_run
  (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint ^invalid_plan i u)
  ^invalid_fn ^invalid_bb 2 {} ^invalid_venom”;

val invalid_inputs = map EVAL [invalid_fn, invalid_bb, invalid_plan, invalid_venom];
val invalid_mload_zero = REWRITE_RULE [EVAL “REPLICATE 32 (0w:word8)”]
  (REWR_CONV window_word_of_zero_bytes
    “word_of_bytes T (0w:256 word) (REPLICATE 32 (0w:word8))”);

val eval_window_step =
  simp_tac std_ss [Once create_halt_run_def] >>
  computeLib.RESTR_EVAL_TAC [“create_halt_run”, “decode_read_at”, “word_of_bytes”] >>
  simp_tac std_ss [invalid_mload_zero, boolTheory.OR_CLAUSES, boolTheory.AND_CLAUSES] >>
  computeLib.RESTR_EVAL_TAC [“create_halt_run”, “decode_read_at”, “word_of_bytes”];

Theorem window_invalid_run:
  ^invalid_run = T
Proof
  rewrite_tac invalid_inputs >>
  eval_window_step >> eval_window_step >> eval_window_step >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

Triviality window_invalid_no_opaque:
  (!x. ~copy_phi_var RETPC_PARAM ^invalid_fn x) /\
  (!x. ~copy_phi_var GAS ^invalid_fn x)
Proof
  conj_tac >> irule copy_phi_var_no_seed >> EVAL_TAC >> rpt strip_tac >> gvs[]
QED

Triviality window_invalid_unit_shape:
  unit_shape_ok ^invalid_unit = T
Proof
  simp[unit_shape_ok_def, fn_shape_ok_def, opaque_use_ok_def,
       retpc_shape_ok_def, gas_var_def, retpc_var_def] >>
  EVAL_TAC >>
  gvs[reachable_inst_def, fn_insts_blocks_def,
      computeLib.RESTR_EVAL_RULE [“copy_phi_var”] window_invalid_no_opaque] >>
  rpt strip_tac >> CCONTR_TAC >> gvs[] >> rpt strip_tac >> gvs[]
QED

val invalid_r = “HD (^invalid_plan).cp_regions”;
val invalid_live = “liveness_analyze ^invalid_fn”;
val invalid_dfg = “dfg_build_function ^invalid_fn”;
val invalid_cfg = “cfg_analyze ^invalid_fn”;
val invalid_ch = “cleanup_caller_height 1 ^invalid_ctx (fcg_analyze ^invalid_ctx) "entry"”;
val invalid_growth = “cleanup_growth_table ^invalid_ctx (fcg_analyze ^invalid_ctx)”;
val invalid_spill = “(^invalid_r).sr_spill_base”;
val invalid_init_ps = “init_cleanup_plan_state ^invalid_ch ^invalid_growth ^invalid_spill 0”;
val invalid_fp = “generate_fn_plan_with_cleanup_analyzed ^invalid_live ^invalid_dfg
  ^invalid_cfg ^invalid_ch ^invalid_growth ^invalid_fn ^invalid_spill 0”;
val invalid_bplan = “generate_block_plan ^invalid_live ^invalid_dfg ^invalid_cfg
  ^invalid_fn ^invalid_bb ^invalid_init_ps”;

val invalid_fn_plan_result = EVAL invalid_fp;
val invalid_block_plan_result = EVAL invalid_bplan;
val (invalid_ops, invalid_after) =
  pairSyntax.dest_pair (optionSyntax.dest_some (rhs (concl invalid_block_plan_result)));
val invalid_body_ops = listSyntax.mk_list
  (tl (fst (listSyntax.dest_list invalid_ops)), “:stack_op”);
val invalid_end = snd
  (pairSyntax.dest_pair (optionSyntax.dest_some (rhs (concl invalid_fn_plan_result))));
val invalid_plan_inputs = map EVAL
  [invalid_unit, invalid_ctx, invalid_r, invalid_live, invalid_dfg, invalid_cfg,
   invalid_ch, invalid_growth, invalid_spill, invalid_init_ps, invalid_asm];
val invalid_code_prefix = rhs (concl (EVAL “TAKE 12 ^invalid_prog”));
val invalid_code_suffix = rhs (concl (EVAL “DROP 12 ^invalid_prog”));
val invalid_code_split = SYM (EVAL “^invalid_code_prefix ++ ^invalid_code_suffix”);

Theorem window_invalid_body_inv:
  body_plan_inv_reloc window_example_policy ^invalid_unit ^invalid_plan ^invalid_prog
    ^invalid_ctx ^invalid_lo ^invalid_o2pc 0 ^invalid_fn ^invalid_r
    ^invalid_live ^invalid_dfg ^invalid_cfg ^invalid_ch ^invalid_growth ^invalid_spill 0
    (^invalid_r).sr_plan ^invalid_end ^invalid_bb ^invalid_init_ps
    (^invalid_init_ps).ps_cleanup_height (^invalid_init_ps).ps_cleanup_promised
    ^invalid_init_ps ^invalid_ops ^invalid_after ^invalid_after [] ^invalid_body_ops
    0 ^invalid_init_ps 0 ^invalid_venom ^invalid_asm 0w 0 [] [] = T
Proof
  simp[body_plan_inv_reloc_def, window_invalid_unit_shape, window_example_entry_def,
       FLOOKUP_FMAP_MAP2] >>
  rewrite_tac (invalid_inputs @ invalid_plan_inputs @ [invalid_codegen]) >>
  rpt conj_tac >> EVAL_TAC >> simp[fn_insts_blocks_def]
  >- (rpt strip_tac >> gvs[])
  >~ [‘lineage_state _ _ _ _ _ _ _’] >-
    (irule lineage_state_entry >> EVAL_TAC)
  >-
    (qexistsl_tac [‘[]’, ‘[]’] >>
     simp[] >> irule dfs_aux_call_entry >> EVAL_TAC)
  >- (qexistsl_tac [‘[]’, ‘[]’, ‘[Var "created"]’] >> simp[])
  >> once_rewrite_tac [invalid_code_split] >> simp[EL_APPEND1]
QED

val invalid_steps =
  List.tabulate (6, fn n => asm_example_steps invalid_prog invalid_lo invalid_o2pc invalid_asm n);

val invalid_terminal = List.last invalid_steps;

Theorem window_invalid_compiled_fault:
  (case ^invalid_step 5 ^invalid_asm of
     AsmFault out => SOME (EL out.as_pc ^invalid_prog, out.as_requests)
   | _ => NONE) = SOME (AsmOp "INVALID",[])
Proof
  rewrite_tac[invalid_terminal] >> EVAL_TAC
QED

Definition window_assert_example_def:
  window_assert_example =
    LUPDATE (mk_inst 1 ASSERT [Var "word"] []) 1 window_invalid_example
End

Definition window_return_example_def:
  window_return_example =
    [mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"];
     mk_inst 1 CREATE [Lit 0w; Lit 0w; Lit 0w] ["last"];
     mk_inst 2 MLOAD [Lit 64w] ["word"];
     mk_inst 3 OR [Var "word"; Lit 1w] ["nonzero"];
     mk_inst 4 ASSERT [Var "nonzero"] [];
     mk_inst 5 ASSIGN [Var "last"] ["unused"];
     mk_inst 6 STOP [] []]
End

Definition window_return_initial_def:
  window_return_initial =
    probe_initial F with <|vs_memory := REPLICATE 96 0w; vs_outcomes :=
      [<|co_created := 1w; co_toDelete := []; co_success := T;
         co_returnData := []; co_accounts := (probe_initial F).vs_accounts;
         co_tStorage := (probe_initial F).vs_transient; co_logs := []|>]|>
End

Theorem window_return_order:
  MAP (\i. i.inst_id) (HD (dft_fn (probe_fn window_return_example)).fn_blocks).bb_instructions =
  [2;3;4;0;1;5;6]
Proof
  EVAL_TAC
QED

fun evaluated tm = rhs (concl (EVAL tm));

fun compile_window name example initial =
  let
    val unit = “window_example_unit ^example”
    val codegen = save_thm ("window_" ^ name ^ "_codegen",
      EVAL “codegen_assembly window_example_policy ^unit”)
    val prog = optionSyntax.dest_some (rhs (concl codegen))
    val ctx = “(^unit).cu_context”
    val fn_tm = “HD (^ctx).ctx_functions”
    val bb = “HD (^fn_tm).fn_blocks”
    val plan = “THE (generate_context_plan ^ctx)”
    val lo = evaluated “SND (compute_label_offsets ^prog)”
    val o2pc = evaluated “build_offset_to_pc ^prog”
    val venom = “window_example_entry ^plan ^lo ^initial”
    val asm = “window_example_asm_state ^initial with as_pc := 1”
  in
    {unit=unit, codegen=codegen, prog=prog, ctx=ctx, fn_tm=fn_tm, bb=bb,
     plan=plan, lo=lo, o2pc=o2pc, venom=venom, asm=asm}
  end;

fun window_run plan fn_tm bb j state =
  “create_halt_run
    (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint ^plan i u)
    ^fn_tm ^bb ^j {} ^state”;

val d_ctx = “(^d_unit).cu_context”;
val d_fn = “HD (^d_ctx).ctx_functions”;
val d_bb = “HD (^d_fn).fn_blocks”;
val d_venom = “window_example_entry ^d_plan ^d_lo (probe_initial F)”;
val d_body_asm = “^d_asm with as_pc := 1”;
val d_run = window_run d_plan d_fn d_bb “6:num” d_venom;

val {unit=assert_unit, codegen=assert_codegen, prog=assert_prog, ctx=assert_ctx,
     fn_tm=assert_fn, bb=assert_bb, plan=assert_plan, lo=assert_lo, o2pc=assert_o2pc,
     venom=assert_venom, asm=assert_asm} =
  compile_window "assert" “window_assert_example” “probe_initial F”;

val {unit=return_unit, codegen=return_codegen, prog=return_prog, ctx=return_ctx,
     fn_tm=return_fn, bb=return_bb, plan=return_plan, lo=return_lo, o2pc=return_o2pc,
     venom=return_venom, asm=return_asm} =
  compile_window "return" “window_return_example” “window_return_initial”;

val assert_run = window_run assert_plan assert_fn assert_bb “2:num” assert_venom;
val return_run = window_run return_plan return_fn return_bb “4:num” return_venom;

Theorem window_d_run:
  ^d_run = T
Proof
  rewrite_tac (map EVAL [d_fn,d_bb,d_plan,d_venom]) >>
  eval_window_step >> eval_window_step >> eval_window_step >> eval_window_step >>
  eval_window_step >> eval_window_step >> eval_window_step >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

Theorem window_assert_run:
  ^assert_run = T
Proof
  rewrite_tac (map EVAL [assert_fn,assert_bb,assert_plan,assert_venom]) >>
  eval_window_step >> eval_window_step >> eval_window_step >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

Theorem window_return_run:
  ^return_run = T
Proof
  rewrite_tac (map EVAL [return_fn,return_bb,return_plan,return_venom]) >>
  eval_window_step >> eval_window_step >> eval_window_step >> eval_window_step >>
  eval_window_step >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

val eval_v = computeLib.RESTR_EVAL_CONV [“word_of_bytes”]
  THENC REWRITE_CONV [invalid_mload_zero, WORD_OR_CLAUSES, WORD_MULT_CLAUSES];
val (d_venom_exit, invalid_venom_exit, assert_venom_exit, return_venom_exit) =
  (eval_v “exec_block 0 ^d_ctx ^d_bb ^d_venom”,
   eval_v “exec_block 0 ^invalid_ctx ^invalid_bb ^invalid_venom”,
   eval_v “exec_block 0 ^assert_ctx ^assert_bb ^assert_venom”,
   eval_v “exec_block 0 ^return_ctx ^return_bb ^return_venom”);

Theorem window_d_venom_exit:
  (case exec_block 0 ^d_ctx ^d_bb ^d_venom of
     Abort Revert_abort out => SOME (out.vs_inst_idx, out.vs_requests)
   | _ => NONE) = SOME (5,[])
Proof
  rewrite_tac[d_venom_exit] >>
  CONV_TAC (RAND_CONV EVAL) >> EVAL_TAC
QED

Theorem window_invalid_venom_exit:
  (case exec_block 0 ^invalid_ctx ^invalid_bb ^invalid_venom of
     Abort ExHalt_abort out => SOME (out.vs_inst_idx, out.vs_requests)
   | _ => NONE) = SOME (1,[])
Proof
  rewrite_tac[invalid_venom_exit] >> EVAL_TAC
QED

Theorem window_assert_venom_exit:
  (case exec_block 0 ^assert_ctx ^assert_bb ^assert_venom of
     Abort Revert_abort out => SOME (out.vs_inst_idx, out.vs_requests)
   | _ => NONE) = SOME (1,[])
Proof
  rewrite_tac[assert_venom_exit] >> EVAL_TAC
QED

fun window_shape_tac fn_tm =
  let val fn_tm = evaluated fn_tm in
  ‘(!x. ~copy_phi_var RETPC_PARAM ^fn_tm x) /\
   (!x. ~copy_phi_var GAS ^fn_tm x)’ by
    (conj_tac >> irule copy_phi_var_no_seed >> EVAL_TAC >> rpt strip_tac >> gvs[]) >>
  simp[unit_shape_ok_def, fn_shape_ok_def, opaque_use_ok_def,
       retpc_shape_ok_def, gas_var_def, retpc_var_def] >>
  EVAL_TAC >>
  gvs[reachable_inst_def, fn_insts_blocks_def] >>
  rpt strip_tac >> CCONTR_TAC >> gvs[] >> rpt strip_tac >> gvs[]
  end;

Theorem window_d_unit_shape:
  unit_shape_ok ^d_unit = T
Proof
  window_shape_tac d_fn
QED

Theorem window_assert_unit_shape:
  unit_shape_ok ^assert_unit = T
Proof
  window_shape_tac assert_fn
QED

Theorem window_return_unit_shape:
  unit_shape_ok ^return_unit = T
Proof
  window_shape_tac return_fn
QED

Triviality window_no_forward_pair:
  EVERY (\i. i.inst_opcode <> RETURNDATACOPY) bb.bb_instructions ==>
  !i j. ~revert_forward_pair bb i j
Proof
  rw[revert_forward_pair_def, get_instruction_def, AllCaseEqs(), listTheory.EVERY_EL] >>
  metis_tac[]
QED

fun window_body_inputs (unit, ctx, fn_tm, bb, plan, prog, lo, o2pc, codegen, shape) =
  let
    val r = “HD (^plan).cp_regions”
    val live = “liveness_analyze ^fn_tm”
    val dfg = “dfg_build_function ^fn_tm”
    val cfg = “cfg_analyze ^fn_tm”
    val ch = “cleanup_caller_height 1 ^ctx (fcg_analyze ^ctx) "entry"”
    val growth = “cleanup_growth_table ^ctx (fcg_analyze ^ctx)”
    val spill = “(^r).sr_spill_base”
    val init_ps = evaluated “init_cleanup_plan_state ^ch ^growth ^spill 0”
    fun some_pair tm = pairSyntax.dest_pair (optionSyntax.dest_some (evaluated tm))
    val (_, fn_end) = some_pair
      “generate_fn_plan_with_cleanup_analyzed ^live ^dfg ^cfg ^ch ^growth ^fn_tm ^spill 0”
    val (ops, after) = some_pair “generate_block_plan ^live ^dfg ^cfg ^fn_tm ^bb ^init_ps”
    val core = evaluated “(^after).ps_stack”
    val code_len = evaluated “LENGTH (execute_plan (^plan).cp_initial_fmp ^ops)”
    val suffix = evaluated “DROP ^code_len ^prog”
    val prefix = evaluated “TAKE ^code_len ^prog”
    val code_split = SYM (EVAL “^prefix ++ ^suffix”)
    val rewrites = map EVAL [unit,ctx,fn_tm,bb,plan,r,live,dfg,cfg,ch,growth,spill]
    fun cursor k =
      let
        val (pre, ps) = some_pair
          “generate_block_insts_prefix ^live ^dfg ^cfg ^fn_tm (^bb).bb_label
            (bb_is_halting ^bb) 0 (LENGTH (^bb).bb_instructions) 0 ^k
            (non_param_insts ^bb) ^init_ps”
        val next = evaluated “DROP (1 + LENGTH ^pre) ^ops”
      in (pre, ps, next) end
    fun instance k venom asm =
      let
        val (pre, ps, next) = cursor k
        val term = “body_plan_inv_reloc window_example_policy ^unit ^plan ^prog
          ^ctx ^lo ^o2pc 0 ^fn_tm ^r ^live ^dfg ^cfg ^ch ^growth ^spill 0
          (^r).sr_plan ^fn_end ^bb ^init_ps
          (^init_ps).ps_cleanup_height (^init_ps).ps_cleanup_promised
          ^init_ps ^ops ^after ^after ^pre ^next ^k ^ps 0 ^venom ^asm 0w 0 [] []”
        val extra_rewrites = [codegen, shape, window_example_entry_def]
        val setup = CONV_TAC (LAND_CONV (REWR_CONV body_plan_inv_reloc_def))
        val resolve = pure_rewrite_tac (EQ_CLAUSES :: rewrites @ extra_rewrites)
        val plan_witnesses = pure_rewrite_tac [block_plan_state_def] >>
          qexistsl_tac [‘[]’, ‘^init_ps’, ‘[]’, ‘^init_ps’, ‘^pre’] >> EVAL_TAC
        val no_forward = MATCH_MP window_no_forward_pair
          (EQT_ELIM (EVAL “EVERY (\i. i.inst_opcode <> RETURNDATACOPY)
             (^(evaluated bb)).bb_instructions”))
        val finish =
          simp[fn_insts_blocks_def]
          >> FIRST
            [rpt strip_tac >> gvs[FLOOKUP_FUN_FMAP] >> rw[] >>
               simp[codegenRelTheory.operand_val_def] >> NO_TAC,
             irule lineage_state_entry >> EVAL_TAC >> NO_TAC,
             qexistsl_tac [‘[]’, ‘[]’] >> simp[] >> irule dfs_aux_call_entry >>
               EVAL_TAC >> NO_TAC,
             qexistsl_tac [‘[]’, ‘[]’, ‘^core’] >> simp[] >> NO_TAC,
             once_rewrite_tac [code_split] >> simp[EL_APPEND1]]
      in (term,setup,resolve >> rewrite_tac [no_forward],plan_witnesses,finish) end
  in (cursor, instance) end;

val (_, d_body) = window_body_inputs
  (d_unit,d_ctx,d_fn,d_bb,d_plan,d_prog,d_lo,d_o2pc,d_codegen,window_d_unit_shape);
val (_, assert_body) = window_body_inputs
  (assert_unit,assert_ctx,assert_fn,assert_bb,assert_plan,assert_prog,assert_lo,
   assert_o2pc,assert_codegen,window_assert_unit_shape);
val (return_cursor, return_body) = window_body_inputs
  (return_unit,return_ctx,return_fn,return_bb,return_plan,return_prog,return_lo,
   return_o2pc,return_codegen,window_return_unit_shape);

val (d_body_goal, d_body_setup, d_body_resolve, d_body_plan, d_body_finish) = d_body “0:num” d_venom d_body_asm;
val (assert_body_goal, assert_body_setup, assert_body_resolve, assert_body_plan, assert_body_finish) = assert_body “0:num” assert_venom assert_asm;
val (return_body_goal, return_body_setup, return_body_resolve, return_body_plan, return_body_finish) = return_body “0:num” return_venom return_asm;

Theorem window_d_body_inv:
  ^d_body_goal = T
Proof
  d_body_setup >> d_body_resolve >> rpt conj_tac >>
  TRY (d_body_plan >> NO_TAC) >>
  TRY (qmatch_goalsub_rename_tac ‘fn_frame_inv _ _ _ _ _ _ _ _ _ _’ >>
       pure_rewrite_tac [fn_frame_inv_def, context_venom_asm_rel_def, frame_view_def]) >>
  EVAL_TAC >>
  d_body_finish
QED

Theorem window_assert_body_inv:
  ^assert_body_goal = T
Proof
  assert_body_setup >> assert_body_resolve >> rpt conj_tac >>
  TRY (assert_body_plan >> NO_TAC) >>
  TRY (qmatch_goalsub_rename_tac ‘fn_frame_inv _ _ _ _ _ _ _ _ _ _’ >>
       pure_rewrite_tac [fn_frame_inv_def, context_venom_asm_rel_def, frame_view_def]) >>
  EVAL_TAC >>
  assert_body_finish
QED

Theorem window_return_body_inv:
  ^return_body_goal = T
Proof
  return_body_setup >> return_body_resolve >> rpt conj_tac >>
  TRY (return_body_plan >> NO_TAC) >>
  TRY (qmatch_goalsub_rename_tac ‘fn_frame_inv _ _ _ _ _ _ _ _ _ _’ >>
       pure_rewrite_tac [fn_frame_inv_def, context_venom_asm_rel_def, frame_view_def]) >>
  EVAL_TAC >>
  return_body_finish
QED

fun block_prefix_steps bb initial k =
  let
    fun step (n, state) =
      if n = k then state
      else
        let
          val result = fst (pairSyntax.dest_pair (rhs (concl (eval_v “block_step ^bb ^state”))))
          val post = rand result
        in step (n+1, post) end
  in step (0, initial) end;

val invalid_before_assert = block_prefix_steps invalid_bb invalid_venom 1;
val invalid_at_assert = asm_example_steps invalid_prog invalid_lo invalid_o2pc invalid_asm 2;
val invalid_assert_asm = rand (rhs (concl invalid_at_assert));
val invalid_assert_exit =
  asm_example_steps invalid_prog invalid_lo invalid_o2pc invalid_assert_asm 3;
val invalid_assert_run = window_run invalid_plan invalid_fn invalid_bb “2:num” invalid_before_assert;

Theorem window_invalid_exit_instance:
  (^invalid_assert_run /\
   get_instruction ^invalid_bb (^invalid_before_assert).vs_inst_idx =
     SOME (EL 1 (^invalid_bb).bb_instructions) /\
   (EL 1 (^invalid_bb).bb_instructions).inst_opcode = ASSERT_UNREACHABLE /\
   (^invalid_before_assert).vs_inst_idx < 2 /\
   asm_steps ^invalid_lo ^invalid_o2pc ^invalid_prog 2 ^invalid_asm =
     AsmOK ^invalid_assert_asm /\
   (^invalid_assert_asm).as_requests = (^invalid_before_assert).vs_requests /\
   (case (block_step ^invalid_bb ^invalid_before_assert,
          exec_block 0 ^invalid_ctx ^invalid_bb ^invalid_before_assert,
          asm_steps ^invalid_lo ^invalid_o2pc ^invalid_prog 3 ^invalid_assert_asm) of
      ((Abort ExHalt_abort post,T),Abort ExHalt_abort end_v,AsmFault out) =>
        post = end_v /\ out.as_pc < LENGTH ^invalid_prog /\
        EL out.as_pc ^invalid_prog = AsmOp "INVALID" /\
        out.as_requests = post.vs_requests /\
        post.vs_requests = (^invalid_before_assert).vs_requests
    | _ => F)) = T
Proof
  rewrite_tac[invalid_at_assert,invalid_assert_exit] >> simp[] >>
  conj_tac
  >- (rewrite_tac invalid_inputs >> eval_window_step >> eval_window_step >>
      CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[])
  >> EVAL_TAC
QED

val assert_asm_exit = asm_example_steps assert_prog assert_lo assert_o2pc assert_asm 9;
val d_body_exit = asm_example_steps d_prog d_lo d_o2pc d_body_asm 18;

Theorem window_assert_exit_instance:
  (case (exec_block 0 ^assert_ctx ^assert_bb ^assert_venom,
         asm_steps ^assert_lo ^assert_o2pc ^assert_prog 9 ^assert_asm) of
     (Abort Revert_abort post,AsmRevert out) =>
       SOME (out.as_requests,post.vs_requests,(^assert_venom).vs_requests)
   | _ => NONE) = SOME ([],[],[])
Proof
  rewrite_tac[assert_venom_exit,assert_asm_exit] >> EVAL_TAC
QED

Theorem window_d_exit_instance:
  (case (exec_block 0 ^d_ctx ^d_bb ^d_venom,
         asm_steps ^d_lo ^d_o2pc ^d_prog 18 ^d_body_asm) of
     (Abort Revert_abort post,AsmRevert out) =>
       SOME (out.as_requests,post.vs_requests,(^d_venom).vs_requests)
   | _ => NONE) = SOME ([],[],[])
Proof
  rewrite_tac[d_venom_exit,d_body_exit] >> EVAL_TAC
QED

val return_first = block_prefix_steps return_bb return_venom 3;
val return_second = block_prefix_steps return_bb return_venom 4;
val return_block_step = eval_v “block_step ^return_bb ^return_first”;
val return_first_inst = evaluated “EL 3 (^return_bb).bb_instructions”;
val return_second_inst = evaluated “EL 4 (^return_bb).bb_instructions”;

val (before_create_ops, _, _) = return_cursor “3:num”;
val (after_create_ops, _, _) = return_cursor “4:num”;
val before_create_count = numSyntax.int_of_term
  (evaluated “LENGTH (execute_plan (^return_plan).cp_initial_fmp ^before_create_ops)”);
val after_create_count = numSyntax.int_of_term
  (evaluated “LENGTH (execute_plan (^return_plan).cp_initial_fmp ^after_create_ops)”);
val first_create_count = 1 + valOf (List.find
  (fn n => aconv (evaluated “EL ^(numSyntax.term_of_int n) ^return_prog”) “AsmOp "CREATE"”)
  (List.tabulate(after_create_count + 1, I)));
val second_create_count = 1 + valOf (List.find
  (fn n => aconv (evaluated “EL ^(numSyntax.term_of_int n) ^return_prog”) “AsmOp "CREATE"”)
  (List.tabulate(5, fn n => 1 + after_create_count + n)));

fun returning_asm_steps n = asm_example_steps return_prog return_lo return_o2pc return_asm n;
val return_before_step = returning_asm_steps before_create_count;
val return_after_step = returning_asm_steps after_create_count;
val return_first_asm = rand (rhs (concl return_before_step));
val return_second_asm = rand (rhs (concl return_after_step));
val return_first_mid_step = returning_asm_steps (first_create_count - 2);
val return_first_mid = rand (rhs (concl return_first_mid_step));
val return_first_cut_step = asm_example_steps return_prog return_lo return_o2pc return_first_mid 1;
val return_second_mid_step = returning_asm_steps (second_create_count - 2);
val return_second_mid = rand (rhs (concl return_second_mid_step));
val return_second_fault_step = asm_example_steps return_prog return_lo return_o2pc return_second_mid 1;

val return_rq = “venom_create_request ^return_first 0w 0w 0w NONE”;
val return_tail_run = window_run return_plan return_fn return_bb “4:num” return_second;

val (return_first_body_goal, return_first_body_setup, return_first_body_resolve, return_first_body_plan, return_first_body_finish) = return_body “3:num” return_first return_first_asm;
val (return_second_body_goal, return_second_body_setup, return_second_body_resolve, return_second_body_plan, return_second_body_finish) = return_body “4:num” return_second return_second_asm;

Theorem window_return_first_body_inv:
  ^return_first_body_goal = T
Proof
  return_first_body_setup >> return_first_body_resolve >> rpt conj_tac >>
  TRY (return_first_body_plan >> NO_TAC) >>
  TRY (qmatch_goalsub_rename_tac ‘fn_frame_inv _ _ _ _ _ _ _ _ _ _’ >>
       pure_rewrite_tac [fn_frame_inv_def, context_venom_asm_rel_def, frame_view_def]) >>
  EVAL_TAC >>
  return_first_body_finish
QED

val return_static_facts = CONJUNCTS (REWRITE_RULE [body_plan_inv_reloc_def]
  (EQT_ELIM window_return_first_body_inv));

val return_fn_value = evaluated return_fn;

Triviality window_return_no_retpc:
  !x. ~copy_phi_var RETPC_PARAM ^return_fn_value x
Proof
  irule copy_phi_var_no_seed >> EVAL_TAC >> rpt strip_tac >> gvs[]
QED

Theorem window_return_second_body_inv:
  ^return_second_body_goal = T
Proof
  return_second_body_setup >> pure_once_rewrite_tac [EQ_CLAUSES] >> rpt conj_tac >>
  TRY (FIRST (map ACCEPT_TAC return_static_facts)) >>
  return_second_body_resolve >>
  TRY (return_second_body_plan >> NO_TAC) >>
  TRY (qmatch_goalsub_rename_tac ‘fn_frame_inv _ _ _ _ _ _ _ _ _ _’ >>
       pure_rewrite_tac [fn_frame_inv_def, context_venom_asm_rel_def, frame_view_def]) >>
  EVAL_TAC >>
  return_second_body_finish >>
  simp[codegenRelTheory.operand_val_def] >> EVAL_TAC >>
  simp[FLOOKUP_FUN_FMAP, window_return_no_retpc]
QED

Theorem window_return_tail:
  ^return_tail_run = T
Proof
  rewrite_tac (map EVAL [return_fn,return_bb,return_plan]) >>
  eval_window_step >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

Theorem window_return_create_step:
  (get_instruction ^return_bb 3 = SOME ^return_first_inst /\
   3 < (4:num) /\ (^return_first_inst).inst_opcode = CREATE /\
   eval_operands (^return_first_inst).inst_operands ^return_first = SOME [0w;0w;0w] /\
   source_memory_reads_disjoint ^return_plan ^return_first_inst ^return_first /\
   block_step ^return_bb ^return_first = (OK ^return_second,F) /\
   (^return_first_mid).as_pc < LENGTH ^return_prog /\
   EL (^return_first_mid).as_pc ^return_prog = AsmOp "CREATE" /\
   (^return_first_mid).as_requests = (^return_first).vs_requests /\
   (case asm_steps ^return_lo ^return_o2pc ^return_prog 1 ^return_first_mid of
      AsmOK cut =>
        cut.as_requests = record_request ^return_rq (^return_first).vs_requests /\
        cut.as_requests = (^return_second).vs_requests /\
        cut.as_requests = (^return_second_asm).as_requests /\
        cut.as_requests = [^return_rq] /\
        cut.as_outcomes = []
    | _ => F)) = T
Proof
  rewrite_tac[return_block_step,return_first_cut_step] >> EVAL_TAC
QED

Theorem window_return_exit_instance:
  (get_instruction ^return_bb 4 = SOME ^return_second_inst /\
   (^return_second_inst).inst_opcode = CREATE /\
   source_memory_reads_disjoint ^return_plan ^return_second_inst ^return_second /\
   (^return_second_mid).as_pc < LENGTH ^return_prog /\
   EL (^return_second_mid).as_pc ^return_prog = AsmOp "CREATE" /\
   (case (block_step ^return_bb ^return_second,
          asm_steps ^return_lo ^return_o2pc ^return_prog 1 ^return_second_mid) of
      ((Abort ExHalt_abort post,T),AsmFault out) =>
        post.vs_requests = [^return_rq] /\ out.as_requests = post.vs_requests /\
        out.as_requests = (^return_second_mid).as_requests /\
        post.vs_requests = (^return_second).vs_requests
    | _ => F)) = T
Proof
  rewrite_tac[return_second_fault_step] >> EVAL_TAC
QED

val return_first_prefix =
  asm_example_steps return_prog return_lo return_o2pc return_first_asm 3;
val return_first_full =
  asm_example_steps return_prog return_lo return_o2pc return_first_asm 4;
val return_whole_asm_exit = returning_asm_steps (second_create_count - 1);

Theorem window_return_create_cut:
  asm_steps ^return_lo ^return_o2pc ^return_prog 3 ^return_first_asm = AsmOK ^return_first_mid /\
  asm_steps ^return_lo ^return_o2pc ^return_prog 4 ^return_first_asm = AsmOK ^return_second_asm
Proof
  rewrite_tac[return_first_prefix, return_first_full]
QED

Theorem window_return_whole_exit:
  (case (exec_block 0 ^return_ctx ^return_bb ^return_venom,
         asm_steps ^return_lo ^return_o2pc ^return_prog 15 ^return_asm) of
      (Abort ExHalt_abort post,AsmFault out) =>
        SOME (post.vs_inst_idx,EL out.as_pc ^return_prog,
              post.vs_requests,out.as_requests,venom_asm_terminal_rel post out)
    | _ => NONE) = SOME (4,AsmOp "CREATE",[^return_rq],[^return_rq],T)
Proof
  rewrite_tac[return_venom_exit,return_whole_asm_exit] >> EVAL_TAC
QED

Theorem window_d_dft_result_instance:
  (case (exec_block 0 (probe_ctx (probe_fn probe_d)) (probe_bb probe_d) (probe_initial F),
         exec_block 0 ^d_ctx ^d_bb ^d_venom) of
     (Abort ExHalt_abort source,Abort Revert_abort scheduled) =>
       SOME (source.vs_inst_idx, scheduled.vs_inst_idx,
             source.vs_requests, scheduled.vs_requests,
             dft_res_rel (Abort ExHalt_abort source) (Abort Revert_abort scheduled))
   | _ => NONE) = SOME (0,5,[],[],T)
Proof
  rewrite_tac[d_venom_exit, dftRunRelTheory.dft_res_rel_def] >> EVAL_TAC >> simp[]
QED
