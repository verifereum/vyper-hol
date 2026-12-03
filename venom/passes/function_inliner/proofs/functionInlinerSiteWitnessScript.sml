Theory functionInlinerSiteWitness
Ancestors
  functionInlinerSiteInv functionInlinerReviewWitness functionInlinerShapeCheck
  functionInlinerPtrWitness functionInlinerDefs fcgDefs contextCodegenRel
  venomExecSemantics venomInst venomState vyperCompiler list
Libs
  finite_mapLib wordsLib

Definition site_rfp_ctx_def:
  site_rfp_ctx =
    mk_venom_context
      [mk_raw_function "entry"
        [witness_block "entry"
          [mk_inst 0 INVOKE [Label "helper"] [];
           mk_inst 1 INVOKE [Label "wrapper"; Lit 0w] [];
           mk_inst 2 STOP [] []]];
       mk_raw_function "wrapper"
        [witness_block "wrapper"
          [mk_inst 10 PARAM [Lit 0w] ["z"];
           mk_inst 11 RETPC_PARAM [Lit 1w] ["pc"];
           mk_inst 12 INVOKE [Label "helper"] [];
           mk_inst 13 ALLOCA [Lit 32w] ["p"];
           mk_inst 14 RETURNDATACOPY [Var "p"; Var "z"; Lit 0w] [];
           mk_inst 15 REVERT [Var "p"; Lit 0w] []]];
       mk_raw_function "helper"
        [witness_block "helper"
          [mk_inst 20 RETPC_PARAM [Lit 0w] ["pc"];
           mk_inst 21 ASSIGN [Lit 0w] ["unused"];
           mk_inst 22 RET [Var "pc"] []]]]
      (SOME "entry")
End

Definition site_rfp_first_round_def:
  site_rfp_first_round =
    function_inliner_round site_rfp_ctx
      (build_call_walk (fcg_analyze site_rfp_ctx) "entry") 0
      <| is_inline_count := 0; is_label_counter := 0;
         is_next_inst_id := 23 |>
End

(* The helper is over the first threshold and still has two sites after
   the wrapper has been inlined. Raise the threshold for the second round. *)
Definition site_rfp_second_round_def:
  site_rfp_second_round =
    case site_rfp_first_round of
      NONE => site_rfp_ctx
    | SOME (C, walk, ist) =>
        case function_inliner_round C walk 1 ist of
          NONE => C
        | SOME (C', _, _) => C'
End

Definition site_rfp_clone_def:
  site_rfp_clone =
    EL 2 (HD (function_inliner_ctx 0 site_rfp_ctx).ctx_functions).fn_blocks
End

Theorem inliner_site_rfp_witness:
  OPTION_MAP FST site_rfp_first_round =
    SOME (function_inliner_ctx 0 site_rfp_ctx) /\
  MAP (\f. f.fn_name) (function_inliner_ctx 0 site_rfp_ctx).ctx_functions =
    ["entry"; "helper"] /\
  MAP (\f. f.fn_name) site_rfp_second_round.ctx_functions = ["entry"] /\
  ~revert_forward_pair (HD (EL 1 site_rfp_ctx.ctx_functions).fn_blocks) 4 5 /\
  revert_forward_pair site_rfp_clone 4 5 /\
  (EL 2 site_rfp_clone.bb_instructions).inst_opcode = INVOKE /\
  MAP (\i. i.inst_opcode)
    (EL 5 (HD site_rfp_second_round.ctx_functions).fn_blocks).bb_instructions =
    [ALLOCA; RETURNDATACOPY; REVERT] /\
  ~revert_forward_pair
    (EL 5 (HD site_rfp_second_round.ctx_functions).fn_blocks) 1 2
Proof
  rewrite_tac[GSYM rfp_check_eq] >> rpt conj_tac >> EVAL_TAC
QED

Theorem inliner_site_rfp_unsafe:
  ~rfp_cut_safe_at (HD (function_inliner_ctx 0 site_rfp_ctx).ctx_functions)
    ((init_venom_state "inl0_wrapper") with vs_inst_idx := 4)
Proof
  simp[rfp_cut_safe_at_def] >>
  qexistsl_tac [`site_rfp_clone`, `4`, `5`] >>
  rewrite_tac[GSYM rfp_check_eq] >> EVAL_TAC
QED

Definition site_fit_ctx_def:
  site_fit_ctx =
    mk_venom_context
      [mk_raw_function "entry"
        [witness_block "entry"
          [mk_inst 0 JNZ [Lit 0w; Label "left"; Label "right"] []];
         witness_block "left"
          [mk_inst 1 INVOKE [Label "callee"] [];
           mk_inst 2 STOP [] []];
         witness_block "right"
          [mk_inst 3 INVOKE [Label "callee"] [];
           mk_inst 4 ALLOCA [Lit 96w] ["tail"];
           mk_inst 5 STOP [] []]];
       mk_raw_function "callee"
        [witness_block "callee"
          [mk_inst 10 RETPC_PARAM [Lit 0w] ["pc"];
           mk_inst 11 ALLOCA [Lit 32w] ["local"];
           mk_inst 12 REVERT [Lit 0w; Lit 0w] []]]]
      (SOME "entry")
End

Definition site_fit_mid_def:
  site_fit_mid =
    site_fit_ctx with ctx_functions :=
      FST (inline_at_site (fcg_analyze site_fit_ctx).fcg_reachable
        (EL 1 site_fit_ctx.ctx_functions) 1 site_fit_ctx.ctx_functions
        <| is_inline_count := 0; is_label_counter := 0;
           is_next_inst_id := 13 |>)
End

Definition site_fit_final_def:
  site_fit_final = function_inliner_ctx 5 site_fit_ctx
End

Definition site_fit_alloca_sum_def:
  site_fit_alloca_sum fn =
    SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts fn)))
End

Theorem site_fit_alloca_sum_reachable[local]:
  wf_function fn /\ site_fit_alloca_sum (reachable_fn_eval fn) = n ==>
  site_fit_alloca_sum (reachable_fn fn) = n
Proof
  metis_tac[reachable_fn_eval]
QED

Theorem inliner_reachable_alloca_sum_can_decrease:
  site_fit_alloca_sum (HD site_fit_mid.ctx_functions) = 128 /\
  site_fit_alloca_sum (HD site_fit_final.ctx_functions) =
    160 /\
  site_fit_alloca_sum (reachable_fn (HD site_fit_mid.ctx_functions)) = 128 /\
  site_fit_alloca_sum
    (reachable_fn (HD site_fit_final.ctx_functions)) =
    64 /\
  MAP (\f. f.fn_name) site_fit_final.ctx_functions =
    ["entry"]
Proof
  rpt conj_tac >> TRY (irule site_fit_alloca_sum_reachable) >>
  EVAL_TAC >> simp[]
QED

Theorem inliner_site_fit_frontier_witness:
  (case run_block 4 site_fit_mid
          (HD (HD site_fit_mid.ctx_functions).fn_blocks)
          (init_venom_state "entry") of
     OK s =>
       s.vs_current_bb = "right" /\
       OPTION_MAP (\t. t.vs_alloca_next)
         (setup_callee (EL 1 site_fit_mid.ctx_functions) [0w] s) = SOME 0
   | _ => F) /\
  (case run_block 4 site_fit_final
          (HD (HD site_fit_final.ctx_functions).fn_blocks)
          (init_venom_state "entry") of
     OK s =>
       s.vs_current_bb = "right" /\
       (case run_block 4 site_fit_final
               (EL 2 (HD site_fit_final.ctx_functions).fn_blocks) s of
          OK t => t.vs_current_bb = "inl1_callee" /\ t.vs_alloca_next = 0
        | _ => F)
   | _ => F)
Proof
  conj_tac >> EVAL_TAC
QED

Definition site_loop_ctx_def:
  site_loop_ctx =
    mk_venom_context
      [mk_raw_function "entry"
        [witness_block "entry"
          [mk_inst 0 ASSIGN [Lit 2w] ["left"];
           mk_inst 1 JMP [Label "loop"] []];
         witness_block "loop"
          [mk_inst 2 INVOKE [Label "callee"] [];
           mk_inst 3 SUB [Var "left"; Lit 1w] ["left"];
           mk_inst 4 JNZ [Var "left"; Label "alloc"; Label "done"] []];
         witness_block "alloc"
          [mk_inst 5 ALLOCA [Lit 96w] ["caller"];
           mk_inst 6 JMP [Label "loop"] []];
         witness_block "done" [mk_inst 7 STOP [] []]];
       mk_raw_function "callee"
        [witness_block "callee"
          [mk_inst 10 RETPC_PARAM [Lit 0w] ["pc"];
           mk_inst 11 ALLOCA [Lit 32w] ["callee"];
           mk_inst 12 RET [Var "pc"] []]]]
      (SOME "entry")
End

Definition site_loop_out_def:
  site_loop_out = function_inliner_ctx 0 site_loop_ctx
End

Definition site_run_blocks_def:
  site_run_blocks C fn [] s = OK s /\
  site_run_blocks C fn (label::labels) s =
    case lookup_block s.vs_current_bb fn.fn_blocks of
      NONE => Error "missing witness block"
    | SOME bb =>
        if s.vs_current_bb <> label then Error "unexpected witness block"
        else
          case run_block 4 C bb s of
            OK t => site_run_blocks C fn labels t
          | other => other
End

Theorem inliner_loop_alloca_frontiers:
  (case site_run_blocks site_loop_ctx (HD site_loop_ctx.ctx_functions)
          ["entry"; "loop"; "alloc"] (init_venom_state "entry") of
     OK s =>
       s.vs_current_bb = "loop" /\
       (case setup_callee (EL 1 site_loop_ctx.ctx_functions) [0w] s of
          SOME t =>
            t.vs_alloca_next = 96 /\
            t.vs_alloca_next +
              alloca_size (EL 1 (fn_insts (EL 1 site_loop_ctx.ctx_functions))) =
            128
        | NONE => F)
   | _ => F) /\
  (case site_run_blocks site_loop_out (HD site_loop_out.ctx_functions)
          ["entry"; "loop"; "inl0_callee"; "inl0_inline_return0"; "alloc";
           "loop"] (init_venom_state "entry") of
     OK s => s.vs_current_bb = "inl0_callee" /\ s.vs_alloca_next = 128
   | _ => F)
Proof
  conj_tac >> EVAL_TAC >> simp[]
QED
