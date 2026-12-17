Theory createHaltWindowExamples
Ancestors
  createHaltWindowStatements createHaltDefs dftCreateHaltBlockProbe
  codegen asmSem symbolResolve stackOpSim venomCompilerTypes finite_map words byte rich_list
  fnFramePrefix fmpWfDefs staticLayoutWf venomWf codegenReadyCompute
  venomState venomExecSemantics decodeAbortDefs contextCodegenRel
  fnBlockBodySteps stackPlanGen fnPlanLineage unitShapeDefs
  frameRel fnBlockPlanStatic fnPlanPlaceRevertPostamble venomInst
  createHaltWindowHandoff asmOwnCreateWindowTrace asmOwnProtectedWithin asmSymSemWithin
  asmSymOwnCode asmSymSem asmSpliceOwn asmSymWithin asmOwnProtectedTrace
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

Definition window_log_example_def:
  window_log_example =
    [mk_inst 0 LOG [Lit 0w; Lit 0w; Lit 0w] ["ghost"];
     mk_inst 1 ASSERT [Var "ghost"] [];
     mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"];
     mk_inst 3 STOP [] []]
End

val log_fn = “probe_fn window_log_example”;
val log_bb = “probe_bb window_log_example”;
val log_ctx = “probe_ctx ^log_fn”;

Theorem window_log_shape:
  inst_wf (HD window_log_example) = F
Proof
  EVAL_TAC
QED

Theorem window_log_run:
  create_halt_run (\fn i u. i.inst_opcode <> LOG)
    ^log_fn ^log_bb 2 {} (probe_initial F) = T
Proof
  rewrite_tac (map EVAL [log_fn, log_bb, “probe_initial F”]) >>
  eval_window_step >> gen_tac >> eval_window_step >> eval_window_step >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >>
  Cases_on ‘w = 0w’ >> gvs[] >> eval_window_step >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

Theorem window_log_exec:
  exec_block 0 ^log_ctx ^log_bb (probe_initial F) = Error "undefined operand"
Proof
  EVAL_TAC
QED

Definition window_decode_word_example_def:
  window_decode_word_example =
    [mk_inst 0 MLOAD [Lit 64w] ["gate"];
     mk_inst 1 MLOAD [Var "gate"] ["word"];
     mk_inst 2 ASSERT [Var "gate"] [];
     mk_inst 3 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"];
     mk_inst 4 STOP [] []]
End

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

val (d_cursor, d_body) = window_body_inputs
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

val decode_word_fn = evaluated “probe_fn window_decode_word_example”;
val decode_word_bb = evaluated “probe_bb window_decode_word_example”;
val decode_word_inst = evaluated “EL 1 (^decode_word_bb).bb_instructions”;
fun decode_word_state w = evaluated
  “update_var "gate" ^w (probe_initial F) with vs_inst_idx := 1”;
val decode_zero = decode_word_state “0w:256 word”;
val decode_one = decode_word_state “1w:256 word”;
val eval_decoder = computeLib.RESTR_EVAL_CONV
  [“read_window_anchored”, “pure_decode_run”, “word_of_bytes”, “decode_abort_prefix_at”];
val eval_decoder_prefix = computeLib.RESTR_EVAL_CONV
  [“read_window_anchored”, “pure_decode_run”, “word_of_bytes”]
  THENC REWRITE_CONV [invalid_mload_zero, window_word_of_zero_bytes];

val enter_decoder =
  rewrite_tac [decode_read_at_def] >> CONV_TAC eval_decoder >> simp[] >>
  rewrite_tac [decode_abort_prefix_at_def] >> CONV_TAC eval_decoder_prefix >> simp[];

Theorem window_decode_fact_at_zero:
  decode_read_at ^decode_word_fn ^decode_word_inst ^decode_zero = T
Proof
  enter_decoder >>
  qexists_tac ‘2’ >> simp[] >> conj_tac
  >- (simp[read_window_anchored_def] >> rpt strip_tac >>
      ‘p = 2’ by decide_tac >> gvs[] >>
      disj2_tac >> irule anchored_before_use >> qexistsl_tac [‘1’,‘1’] >>
      rw[writes_between_def, relationTheory.RTC_REFL] >>
      Cases_on ‘i = 1’ >> gvs[] >> decide_tac) >>
  simp [pure_decode_run_def, decode_fault_at_def] >> EVAL_TAC >> simp[]
QED

Theorem window_decode_fact_at_one:
  decode_read_at ^decode_word_fn ^decode_word_inst ^decode_one = F
Proof
  enter_decoder >> rpt strip_tac >>
  Cases_on ‘read_window_anchored (^decode_word_bb).bb_instructions 1 m’ >>
  fs[] >>
  ‘m = 2’ by
    (qpat_x_assum ‘read_window_anchored _ _ _’ mp_tac >>
     simp[read_window_anchored_def] >> strip_tac >>
     ‘m = 2 \/ m = 3 \/ m = 4’ by decide_tac >>
     gvs[]) >>
  gvs[] >> qexists_tac ‘0w’ >>
  simp [pure_decode_run_def, decode_fault_at_def] >> EVAL_TAC >> simp[]
QED

val d_first = evaluated “EL 0 (^d_bb).bb_instructions”;
val d_word = evaluated “EL 3 (^d_bb).bb_instructions”;
val d_before_word = block_prefix_steps d_bb d_venom 3;
val d_first_step = eval_v “block_step ^d_bb ^d_venom”;
val d_word_step = eval_v “block_step ^d_bb ^d_before_word”;
val (d_word_pre, _, _) = d_cursor “3:num”;
val d_word_count = numSyntax.int_of_term
  (evaluated “LENGTH (execute_plan (^d_plan).cp_initial_fmp ^d_word_pre)”);
val d_word_prefix = asm_example_steps d_prog d_lo d_o2pc d_body_asm d_word_count;
val d_word_asm = rand (rhs (concl d_word_prefix));
val (d_word_inv, d_word_setup, d_word_resolve, d_word_plan, d_word_finish) =
  d_body “3:num” d_before_word d_word_asm;

Theorem window_d_read_memory_premises:
  (get_instruction ^d_bb 0 = SOME ^d_first /\
   get_instruction ^d_bb 3 = SOME ^d_word /\
   (^d_first).inst_opcode = MLOAD /\ (^d_first).inst_outputs = ["plain"] /\
   (^d_word).inst_opcode = MLOAD /\ (^d_word).inst_outputs = ["word"] /\
   source_memory_reads_disjoint ^d_plan ^d_first ^d_venom /\
   source_memory_reads_disjoint ^d_plan ^d_word ^d_before_word /\
   (case block_step ^d_bb ^d_venom of (OK _,F) => T | _ => F) /\
   (case block_step ^d_bb ^d_before_word of (OK _,F) => T | _ => F)) = T
Proof
  rewrite_tac[d_first_step,d_word_step] >> EVAL_TAC >> rw[] >> EVAL_TAC
QED

Theorem window_d_decoder_word:
  decode_read_at ^d_fn ^d_word ^d_before_word = T
Proof
  rewrite_tac (map EVAL [d_fn]) >> enter_decoder >>
  qexists_tac ‘5’ >> simp[] >> conj_tac
  >- (simp[read_window_anchored_def] >> rpt strip_tac >>
      ‘p = 4 \/ p = 5’ by decide_tac >> gvs[] >> EVAL_TAC >>
      rpt strip_tac >> disj1_tac >>
      FIRST [qexists_tac ‘3’ >> EVAL_TAC >> NO_TAC, qexists_tac ‘4’ >> EVAL_TAC]) >>
  simp_tac std_ss [Once pure_decode_run_def] >>
  CONV_TAC eval_decoder >> simp[WORD_MULT_CLAUSES] >>
  simp_tac std_ss [Once pure_decode_run_def] >>
  CONV_TAC eval_decoder >> simp[decode_fault_at_def] >> EVAL_TAC >> simp[]
QED

Theorem window_d_word_body_inv:
  ^d_word_inv = T
Proof
  d_word_setup >> pure_once_rewrite_tac [EQ_CLAUSES] >> rpt conj_tac >>
  TRY (FIRST (map ACCEPT_TAC (CONJUNCTS
    (REWRITE_RULE [body_plan_inv_reloc_def] (EQT_ELIM window_d_body_inv))))) >>
  d_word_resolve >>
  TRY (d_word_plan >> NO_TAC) >>
  TRY (qmatch_goalsub_rename_tac ‘fn_frame_inv _ _ _ _ _ _ _ _ _ _’ >>
       pure_rewrite_tac [fn_frame_inv_def, context_venom_asm_rel_def, frame_view_def]) >>
  EVAL_TAC >>
  d_word_finish >>
  rewrite_tac[GSYM (EVAL “REPLICATE 96 (0w:word8)”)] >>
  simp[EL_REPLICATE]
QED

val window_gas = “sym_gas_ok (2 * dimword (:256))”;
val no_replaced_reads = “K F : sym_state -> bool”;
val trace_env = “FEMPTY : string |-> word8 list”;

fun window_symbolic_start a =
  evaluated “(sym_init ^a) with sym_base updated_by (\b. b with as_pc := (^a).as_pc)”;

val d_sym = window_symbolic_start d_body_asm;
val return_sym = window_symbolic_start return_asm;
val return_cut = window_symbolic_start return_second_asm;

fun window_trace prog cut depth s =
  “asm_own_create_window_trace ^window_gas ^no_replaced_reads ^prog ^trace_env []
     ^cut ^(numSyntax.term_of_int depth) ^s”;

fun window_budget_eval predicate budget_arg equations tm =
  let
    val (_,args) = strip_comb tm
    val depth = numSyntax.int_of_term (List.nth (args, budget_arg))
    val equation = if depth = 0 then CONJUNCT1 equations else CONJUNCT2 equations
    val numeral = if depth = 0 then ALL_CONV else
      funpow (length args - budget_arg - 1) RATOR_CONV (RAND_CONV numLib.num_CONV)
    val restricted = computeLib.RESTR_EVAL_CONV
      [“word_of_bytes”, predicate]
    val unfold = numeral THENC REWR_CONV equation THENC restricted THENC
      SIMP_CONV (srw_ss()) [invalid_mload_zero, window_push_bytes, WORD_OR_CLAUSES,
        WORD_MULT_CLAUSES, extCallOracleTheory.record_request_def] THENC restricted
    val step = unfold tm
    val next = rhs (concl step)
  in
    if same_const (fst (strip_comb next)) predicate then
      TRANS step (window_budget_eval predicate budget_arg equations next)
    else if aconv next T orelse aconv next F then step
    else raise Fail ("window trace did not evaluate: " ^ term_to_string next)
  end;

val window_trace_eval =
  window_budget_eval “asm_own_create_window_trace” 6 asm_own_create_window_trace_def;

val d_trace = window_trace d_prog “NONE:sym_state option” 18 d_sym;
val return_cut_trace = window_trace return_prog “SOME ^return_cut” 11 return_sym;
val return_full_trace = window_trace return_prog “NONE:sym_state option” 15 return_sym;

Theorem window_d_symbolic_trace:
  ^d_trace = T
Proof
  ACCEPT_TAC (window_trace_eval d_trace)
QED

Theorem window_return_cut_trace:
  ^return_cut_trace = T
Proof
  ACCEPT_TAC (window_trace_eval return_cut_trace)
QED

Theorem window_return_full_trace:
  ^return_full_trace = T
Proof
  ACCEPT_TAC (window_trace_eval return_full_trace)
QED

val {prog=stop_prog, asm=stop_asm, ...} =
  compile_window "stop" “[mk_inst 0 STOP [] []]” “probe_initial F”;
val stop_sym = window_symbolic_start stop_asm;
val empty_sym = window_symbolic_start “window_example_asm_state (probe_initial F)”;
val data_revert_prog = “[AsmPush [1w]; AsmPush []; AsmOp "REVERT"]”;
val copy_fault_prog = “[AsmPush [1w]; AsmPush []; AsmPush []; AsmOp "RETURNDATACOPY"]”;
val no_request_cut = “NONE:sym_state option”;

val stop_trace = window_trace stop_prog no_request_cut 1 stop_sym;
val short_trace = window_trace d_prog no_request_cut 17 d_sym;
val data_revert_trace = window_trace data_revert_prog no_request_cut 3 empty_sym;
val copy_fault_trace = window_trace copy_fault_prog no_request_cut 4 empty_sym;

Theorem window_trace_rejects_normal_halt:
  ^stop_trace = F
Proof
  ACCEPT_TAC (window_trace_eval stop_trace)
QED

Theorem window_trace_rejects_short_budget:
  ^short_trace = F
Proof
  ACCEPT_TAC (window_trace_eval short_trace)
QED

Theorem window_trace_rejects_nonempty_revert:
  ^data_revert_trace = F
Proof
  ACCEPT_TAC (window_trace_eval data_revert_trace)
QED

Theorem window_trace_rejects_copy_fault:
  ^copy_fault_trace = F
Proof
  ACCEPT_TAC (window_trace_eval copy_fault_trace)
QED

Theorem window_trace_rejected_run_results:
  (case sym_steps_own ^stop_prog ^trace_env [] 1 ^stop_sym of
     SymHalt t => EL t.sym_base.as_pc ^stop_prog = AsmOp "STOP"
   | _ => F) = T /\
  (case sym_steps_own ^data_revert_prog ^trace_env [] 3 ^empty_sym of
     SymRevert t => SOME t.sym_base.as_returndata
   | _ => NONE) = SOME [0w] /\
  (case sym_steps_own ^copy_fault_prog ^trace_env [] 4 ^empty_sym of
     SymFault t => EL t.sym_base.as_pc ^copy_fault_prog = AsmOp "RETURNDATACOPY"
   | _ => F) = T
Proof
  CONV_TAC (computeLib.RESTR_EVAL_CONV [“word_of_bytes”]) >>
  rewrite_tac[window_push_bytes] >> EVAL_TAC
QED

Theorem window_d_decoder_plain:
  decode_read_at ^d_fn ^d_first ^(evaluated d_venom) = F
Proof
  rewrite_tac (map EVAL [d_fn]) >> enter_decoder >>
  rpt gen_tac >>
  Cases_on ‘read_window_anchored (^(evaluated d_bb)).bb_instructions 0 m’ >>
  fs[] >>
  ‘m = 2’ by
    (qpat_x_assum ‘read_window_anchored _ _ _’ mp_tac >>
     simp[read_window_anchored_def] >> strip_tac >>
     ‘m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/
      m = 5 \/ m = 6 \/ m = 7 \/ m = 8’ by decide_tac >>
     gvs[] >> qpat_x_assum ‘!p. _’ (qspec_then ‘3’ mp_tac) >>
     EVAL_TAC) >>
  gvs[] >> qexists_tac ‘0w’ >>
  simp_tac std_ss [Once pure_decode_run_def] >> CONV_TAC eval_decoder >>
  simp[WORD_OR_CLAUSES] >>
  simp_tac std_ss [Once pure_decode_run_def] >> CONV_TAC eval_decoder >>
  simp[decode_fault_at_def] >> EVAL_TAC
QED

Theorem window_d_every_word_handoff_premises:
  ((!w. decode_read_at ^d_fn (EL 1 (^d_bb).bb_instructions)
          (update_var "plain" w ^d_venom with vs_inst_idx := 1)) = F) /\
  ((!w. decode_read_at ^d_fn (EL 4 (^d_bb).bb_instructions)
          (update_var "word" w ^d_before_word with vs_inst_idx := 4)) = F)
Proof
  rewrite_tac [decode_read_at_def] >> EVAL_TAC >> simp[]
QED

val d_tail = window_run d_plan d_fn d_bb “6:num” d_before_word;

Theorem window_d_decoder_tail:
  ^d_tail = T
Proof
  rewrite_tac (map EVAL [d_fn,d_bb,d_plan]) >>
  eval_window_step >> eval_window_step >> eval_window_step >> eval_window_step >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

val d_to_revert = asm_example_steps d_prog d_lo d_o2pc d_word_asm (18 - d_word_count);
val d_venom_revert = eval_v “exec_block 0 ^d_ctx ^d_bb ^d_before_word”;

Theorem window_d_decoder_cut:
  (asm_steps ^d_lo ^d_o2pc ^d_prog ^(numSyntax.term_of_int d_word_count) ^d_body_asm =
     AsmOK ^d_word_asm /\
   (^d_word_asm).as_requests = (^d_before_word).vs_requests /\
   (case (exec_block 0 ^d_ctx ^d_bb ^d_before_word,
          asm_steps ^d_lo ^d_o2pc ^d_prog ^(numSyntax.term_of_int (18-d_word_count)) ^d_word_asm) of
      (Abort Revert_abort post, AsmRevert out) =>
        venom_asm_terminal_rel post out /\
        out.as_requests = post.vs_requests /\
        post.vs_requests = (^d_before_word).vs_requests
    | _ => F)) = T
Proof
  rewrite_tac[d_word_prefix,d_to_revert,d_venom_revert] >> EVAL_TAC
QED

val d_at_assert = block_prefix_steps d_bb d_venom 5;
val d_halt_venom = evaluated “next_inst ^d_at_assert”;
val d_halt_inst = evaluated “EL 6 (^d_bb).bb_instructions”;

Theorem window_d_create_source_premises:
  (get_instruction ^d_bb 6 = SOME ^d_halt_inst /\
   (^d_halt_inst).inst_opcode = CREATE /\
   source_memory_reads_disjoint ^d_plan ^d_halt_inst ^d_halt_venom /\
   eval_operands (^d_halt_inst).inst_operands ^d_halt_venom = SOME [0w;0w;0w] /\
   (^d_halt_venom).vs_outcomes = [] /\
   (case block_step ^d_bb ^d_halt_venom of
      (Abort ExHalt_abort post,T) => post.vs_requests = []
    | _ => F)) = T
Proof
  EVAL_TAC
QED

Theorem window_d_returning_create_premise:
  (case block_step ^d_bb ^d_halt_venom of (OK _, F) => T | _ => F) = F
Proof
  EVAL_TAC
QED

val return_split_bound =
  “sym_protected_within ^window_gas ^return_prog ^trace_env [] 0 11 ^return_sym”;

Theorem window_return_split_bound_at_cut:
  ^return_split_bound = F
Proof
  pure_once_rewrite_tac [CONJUNCT1 sym_protected_within_def] >>
  CONV_TAC (LAND_CONV
    (window_budget_eval “sym_run_within_for” 4 sym_run_within_for_def)) >> simp[]
QED

Theorem window_decode_f3_all_words:
  (!w. (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint ^d_plan i u)
       ^decode_word_fn ^decode_word_inst
       (update_var "gate" w (probe_initial F) with vs_inst_idx := 1)) = T
Proof
  rewrite_tac [source_memory_reads_disjoint_def] >>
  ‘EVERY (\r. r.sr_spill_base = r.sr_spill_end) (^d_plan).cp_regions’ by EVAL_TAC >>
  fs[listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED

val (_, d_ps0, _) = d_cursor “0:num”;
val d_abort = rand (evaluated (rhs (concl d_venom_revert)));

Theorem window_d_stopped_cut_premises:
  (asm_steps ^d_lo ^d_o2pc ^d_prog 0 ^d_body_asm = AsmOK ^d_body_asm /\
   sym_steps_mode T ^d_prog ^trace_env [] 0 ^d_sym = SymOK ^d_sym /\
   sym_frame_inv_own ^d_lo ^d_prog ^trace_env []
     ^d_ctx ^d_plan ^d_fn "entry" [] FEMPTY ^d_ps0 ^d_body_asm ^d_sym /\
   create_halt_exempt
     (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint ^d_plan i u)
     ^d_fn ^d_venom /\
   (^d_body_asm).as_requests = (^d_venom).vs_requests /\
   (^d_body_asm).as_requests = (^d_abort).vs_requests) = T
Proof
  pure_once_rewrite_tac [EQ_CLAUSES] >> rpt conj_tac
  >- EVAL_TAC
  >- EVAL_TAC
  >- (rewrite_tac [codegenSymRelTheory.sym_frame_inv_own_def,
                   asmSymBridgeTheory.asm_sym_rel_own_def] >>
      EVAL_TAC >> simp[] >> rw[] >> EVAL_TAC)
  >- (simp [create_halt_exempt_def] >> conj_tac >- EVAL_TAC >>
      qexistsl_tac [‘^d_bb’,‘6’] >> rewrite_tac [window_d_run] >> EVAL_TAC)
  >> EVAL_TAC
QED

Theorem window_d_raw_layout_premises:
  (generate_context_plan (probe_ctx (dft_fn (probe_fn probe_d))) = NONE) /\
  (codegen_assembly window_example_policy
     <|cu_context := probe_ctx (dft_fn (probe_fn probe_d)); cu_data_segment := []|> = NONE) /\
  (((probe_initial F).vs_initial_fmp = n2w (^d_plan).cp_initial_fmp) = F)
Proof
  EVAL_TAC
QED

val d_f3 = “\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint ^d_plan i u”;
val d_first_post = rand (fst (pairSyntax.dest_pair (rhs (concl d_first_step))));
val d_word_post = rand (fst (pairSyntax.dest_pair (rhs (concl d_word_step))));

Theorem window_d_counterfactual_read_continuations:
  ((!w. create_halt_run ^d_f3 ^d_fn ^d_bb 6 {"plain"}
      (update_var "plain" w ^d_first_post)) = T) /\
  ((!w. create_halt_run ^d_f3 ^d_fn ^d_bb 6 {"word"}
      (update_var "word" w ^d_word_post)) = T)
Proof
  rewrite_tac (map EVAL [d_fn,d_bb,d_plan]) >>
  pure_once_rewrite_tac [EQ_CLAUSES] >> conj_tac >> gen_tac
  >- (‘(w:256 word) || 1w <> 0w’ by WORD_DECIDE_TAC >>
      eval_window_step >> eval_window_step >> simp[] >>
      eval_window_step >> eval_window_step >> eval_window_step >> eval_window_step >>
      CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]) >>
  eval_window_step >> simp[WORD_MULT_CLAUSES] >>
  eval_window_step >> eval_window_step >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED
