Theory functionInlinerSiteWitness
Ancestors
  functionInlinerSiteInv functionInlinerReviewWitness functionInlinerShapeCheck
  functionInlinerPtrWitness functionInlinerDefs fcgDefs contextCodegenRel
  functionInlinerContract defsReachCheck o1PassContract ptrDiscipline
  unitTransformDefs lowerDloadDefs contextRawReachable venomExecSemantics
  venomInst venomState vyperCompiler allocaFrontierBound finite_map list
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

Definition site_dalloca_ctx_def:
  site_dalloca_ctx =
    (mk_venom_context
      [mk_raw_function "entry"
        [witness_block "entry"
          [mk_inst 0 INVOKE [Label "helper"] [];
           mk_inst 1 DALLOCA [Lit 32w] ["p"];
           mk_inst 2 MSTORE8 [Var "p"; Lit 2w] [];
           mk_inst 3 RETURN [Lit 32w; Lit 1w] []]];
       mk_raw_function "helper"
        [witness_block "helper"
          [mk_inst 4 RETPC_PARAM [Lit 0w] ["pc"];
           mk_inst 5 DALLOCA [Lit 32w] ["q"];
           mk_inst 6 RET [Var "pc"] []]]]
      (SOME "entry")) with ctx_global_reserved := [(0,96)]
End

Definition site_dalloca_ist_def:
  site_dalloca_ist = <| is_inline_count := 0; is_label_counter := 0;
                 is_next_inst_id := 7 |>
End

Definition site_dalloca_out_def:
  site_dalloca_out =
    site_dalloca_ctx with ctx_functions :=
      FST (inline_at_site (fcg_analyze site_dalloca_ctx).fcg_reachable
        (EL 1 site_dalloca_ctx.ctx_functions) 0
        site_dalloca_ctx.ctx_functions site_dalloca_ist)
End

Definition site_dalloca_initial_def:
  site_dalloca_initial =
    (init_venom_state "entry") with
      <| vs_alloca_next := 96; vs_initial_fmp := 32w; vs_fmp := 32w;
         vs_labels := FEMPTY |+ ("code_end",0w) |>
End

Theorem inliner_dalloca_fixed_bytes_witness:
  (case site_run_blocks site_dalloca_ctx (HD site_dalloca_ctx.ctx_functions)
          ["entry"] site_dalloca_initial of
     Halt s => s.vs_returndata = [2w] | _ => F) /\
  (case site_run_blocks site_dalloca_out (HD site_dalloca_out.ctx_functions)
          ["entry"; "inl0_helper"; "inl0_inline_return0"] site_dalloca_initial of
     Halt s => s.vs_returndata = [0w] | _ => F)
Proof
  conj_tac >> EVAL_TAC >> simp[]
QED

Theorem inliner_dalloca_witness_input_conditions:
  inliner_shape_ok site_dalloca_ctx /\ inliner_input_guard site_dalloca_ctx /\
  o1_run_state_ok site_dalloca_initial /\ fmp_free_ctx site_dalloca_ctx /\
  reserved_intervals_wf site_dalloca_ctx.ctx_global_reserved
Proof
  conj_tac
  >- (irule inliner_shape_check_sound >> conj_tac
      >- (simp[EVERY_MEM] >> rpt strip_tac >>
          irule fn_defs_reach_uses_check_sound >>
          pop_assum mp_tac >> EVAL_TAC >> strip_tac >> gvs[] >> EVAL_TAC) >>
      qexists_tac `witness_rank` >> EVAL_TAC) >>
  conj_tac
  >- (simp[inliner_input_guard_def] >> conj_tac
      >- (match_mp_tac rfp_self_contained_check_guard >> EVAL_TAC) >>
      EVAL_TAC) >>
  simp[o1_run_state_ok_def, o1_initial_state_ok_def, code_layout_valid_def] >>
  EVAL_TAC >> simp[]
QED

Theorem inliner_dalloca_witness_fresh_allocas_fit:
  !fn inst s.
    raw_reachable site_dalloca_initial site_dalloca_out fn inst s /\
    inst.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas inst.inst_id = NONE ==>
    s.vs_alloca_next + alloca_size inst < dimword (:256) /\
    (ctx_has_dalloca site_dalloca_out ==>
     s.vs_alloca_next + alloca_size inst <= w2n site_dalloca_initial.vs_initial_fmp)
Proof
  `!vs C fn inst s. raw_reachable vs C fn inst s ==>
      MEM fn C.ctx_functions /\ MEM inst (fn_insts fn)` by
    (ho_match_mp_tac raw_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
     strip_tac >> metis_tac[lookup_function_MEM, active_inst_mem_fn_insts]) >>
  `EVERY (\fn. EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn))
         site_dalloca_out.ctx_functions` by EVAL_TAC >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem inliner_dalloca_witness_root_out_of_bounds:
  ~inlined_frames_fit site_dalloca_initial site_dalloca_out
Proof
  `?fn inst s. raw_reachable site_dalloca_initial site_dalloca_out fn inst s` by
    (qexistsl_tac [`HD site_dalloca_out.ctx_functions`,
                   `HD (fn_insts (HD site_dalloca_out.ctx_functions))`,
                   `site_dalloca_initial`] >>
     irule raw_reachable_entry >> conj_tac
     >- (qexists_tac `"entry"` >> EVAL_TAC) >>
     conj_tac
     >- (rewrite_tac[active_inst_def] >>
         qexists_tac `HD (HD site_dalloca_out.ctx_functions).fn_blocks` >>
         EVAL_TAC) >>
     qexists_tac `"entry"` >> simp[enters_block_def] >>
     EVAL_TAC >> simp[] >> qexists_tac `site_dalloca_initial` >> EVAL_TAC) >>
  `ctx_has_dalloca site_dalloca_out` by EVAL_TAC >>
  `~(site_dalloca_initial.vs_alloca_next <=
     w2n site_dalloca_initial.vs_initial_fmp)` by EVAL_TAC >>
  metis_tac[inlined_frames_fit_def]
QED
