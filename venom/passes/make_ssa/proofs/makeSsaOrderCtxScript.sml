Theory makeSsaOrderCtx
Ancestors
  makeSsaOrderExec o1MakeSsaParams o1PassLift o1PassContract dftIndexedExec
  venomExecSemantics venomExecProofs venomInst venomWf venomState stateFrame
  venomFnInstsProofs list rich_list passSimulationDefs

Overload ordered_fn =
  ``\f. f with fn_blocks := MAP make_ssa_order_block f.fn_blocks``

Overload ordered_ctx =
  ``\C. C with ctx_functions := MAP ordered_fn C.ctx_functions``

Theorem ordered_fn_entry_label[simp]:
  fn_entry_label (ordered_fn fn) = fn_entry_label fn
Proof
  Cases_on `fn.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def, makeSsaOrderTheory.make_ssa_order_block_label]
QED

Theorem ordered_invoke_result[local]:
  r = r' \/ frame_result_rel r r' ==>
  invoke_result outs s r = invoke_result outs s r' \/
  frame_result_rel (invoke_result outs s r) (invoke_result outs s r')
Proof
  strip_tac >- simp[] >>
  Cases_on `r` >> Cases_on `r'` >>
  qpat_x_assum `frame_result_rel _ _` mp_tac >>
  simp_tac pure_ss [frame_result_rel_def, pairTheory.pair_case_def,
                    exec_result_case_def, invoke_result_def] >>
  simp_tac bool_ss [] >>
  strip_tac >> disj1_tac >>
  drule execution_frame_merge_callee >>
  disch_then (qspec_then `s` assume_tac) >>
  asm_rewrite_tac[]
QED

Theorem make_ssa_order_ctx_step:
  ctx_invoke_param_arity_ok C /\ MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
  (!f t. MEM f C.ctx_functions /\ make_ssa_params_in_range f t ==>
    run_blocks n C f t = run_blocks n (ordered_ctx C) (ordered_fn f) t \/
    frame_result_rel (run_blocks n C f t) (run_blocks n (ordered_ctx C) (ordered_fn f) t)) ==>
  step_inst n C i s = step_inst n (ordered_ctx C) i s \/
  frame_result_rel (step_inst n C i s) (step_inst n (ordered_ctx C) i s)
Proof
  strip_tac >> Cases_on `i.inst_opcode = INVOKE` >- (
    simp[Ntimes step_inst_def 4, lookup_function_map] >>
    Cases_on `decode_invoke i` >> simp[] >>
    PairCases_on `x` >> simp[] >>
    Cases_on `lookup_function x0 C.ctx_functions` >> simp[] >>
    rename1 `lookup_function name C.ctx_functions = SOME callee` >>
    Cases_on `eval_operands x1 s` >> simp[] >>
    `!args. setup_callee (ordered_fn callee) args s = setup_callee callee args s` by
      (gen_tac >> irule setup_callee_entry_label >> simp[]) >>
    simp[] >> Cases_on `setup_callee callee x s` >> simp[] >>
    rename1 `setup_callee callee args s = SOME cs` >>
    pure_rewrite_tac[GSYM invoke_result_def] >>
    irule ordered_invoke_result >>
    `make_ssa_params_in_range callee cs` by
      metis_tac[make_ssa_params_in_range_callee] >>
    metis_tac[lookup_function_MEM]) >>
  simp[step_inst_non_invoke]
QED

Theorem ordered_suffix[local]:
  !xs s.
    (!i t. MEM i xs ==>
      step_inst n C i t = step_inst n (ordered_ctx C) i t \/
      frame_result_rel (step_inst n C i t) (step_inst n (ordered_ctx C) i t)) ==>
    dft_exec_suffix n C xs s = dft_exec_suffix n (ordered_ctx C) xs s \/
    frame_result_rel (dft_exec_suffix n C xs s) (dft_exec_suffix n (ordered_ctx C) xs s)
Proof
  Induct >> simp[dft_exec_suffix_def] >> rpt strip_tac >>
  `step_inst n C h s = step_inst n (ordered_ctx C) h s \/
   frame_result_rel (step_inst n C h s) (step_inst n (ordered_ctx C) h s)` by metis_tac[] >>
  simp[dft_exec_suffix_cons, dft_exec_cons_def]
  >- (Cases_on `step_inst n (ordered_ctx C) h s` >> simp[] >>
      Cases_on `is_terminator h.inst_opcode` >> simp[] >>
      first_x_assum irule >> metis_tac[]) >>
  qpat_x_assum `frame_result_rel _ _` mp_tac >>
  Cases_on `step_inst n C h s` >> Cases_on `step_inst n (ordered_ctx C) h s` >>
  simp[frame_result_rel_def]
QED

Theorem make_ssa_order_ctx_run_block:
  (!i t. MEM i bb.bb_instructions ==>
    step_inst n C i t = step_inst n (ordered_ctx C) i t \/
    frame_result_rel (step_inst n C i t) (step_inst n (ordered_ctx C) i t)) ==>
  run_block n C bb s = run_block n (ordered_ctx C) bb s \/
  frame_result_rel (run_block n C bb s) (run_block n (ordered_ctx C) bb s)
Proof
  strip_tac >> simp[run_block_def] >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[] >>
  rename1 `eval_phis s bb.bb_instructions = OK u` >>
  `!D. exec_block n D bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
    dft_exec_suffix n D (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
      (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (gen_tac >> irule dft_exec_suffix_boundary >> simp[]) >>
  simp[] >> irule ordered_suffix >> metis_tac[MEM_DROP_IMP]
QED

Theorem make_ssa_order_ctx_run_blocks:
  ctx_invoke_param_arity_ok C /\
  EVERY (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn) C.ctx_functions ==>
  !fuel fn s. MEM fn C.ctx_functions /\ make_ssa_params_in_range fn s ==>
    (run_blocks fuel C fn s = run_blocks fuel (ordered_ctx C) fn s \/
     frame_result_rel (run_blocks fuel C fn s) (run_blocks fuel (ordered_ctx C) fn s)) /\
    (run_blocks fuel C fn s = run_blocks fuel (ordered_ctx C) (ordered_fn fn) s \/
     frame_result_rel (run_blocks fuel C fn s)
       (run_blocks fuel (ordered_ctx C) (ordered_fn fn) s))
Proof
  strip_tac >> Induct >- simp[cj 1 run_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  `run_blocks (SUC fuel) C fn s = run_blocks (SUC fuel) (ordered_ctx C) fn s \/
   frame_result_rel (run_blocks (SUC fuel) C fn s)
     (run_blocks (SUC fuel) (ordered_ctx C) fn s)` by
    (simp[run_blocks_unfold] >>
     Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
     rename1 `lookup_block _ _ = SOME bb` >>
     `!i t. MEM i bb.bb_instructions ==>
       step_inst fuel C i t = step_inst fuel (ordered_ctx C) i t \/
       frame_result_rel (step_inst fuel C i t) (step_inst fuel (ordered_ctx C) i t)` by
       (rpt strip_tac >> irule make_ssa_order_ctx_step >> simp[] >>
        qexists_tac `fn` >> simp[] >> metis_tac[lookup_block_MEM, MEM_fn_insts]) >>
     drule make_ssa_order_ctx_run_block >>
     disch_then (qspec_then `s` strip_assume_tac)
     >- (Cases_on `run_block fuel (ordered_ctx C) bb s` >> simp[] >>
         rename1 `run_block fuel (ordered_ctx C) bb s = OK t` >>
         Cases_on `t.vs_halted` >> simp[] >>
         `t.vs_params = s.vs_params` by metis_tac[make_ssa_run_block_ok_params] >>
         `make_ssa_params_in_range fn t` by (fs[make_ssa_params_in_range_def] >> first_assum ACCEPT_TAC) >>
         qpat_x_assum `!fn s. _ ==> _` (qspecl_then [`fn`, `t`] mp_tac) >> simp[]) >>
     qpat_x_assum `frame_result_rel _ _` mp_tac >>
     Cases_on `run_block fuel C bb s` >> Cases_on `run_block fuel (ordered_ctx C) bb s` >>
     simp[frame_result_rel_def]) >>
  conj_tac >- simp[] >>
  `run_blocks (SUC fuel) (ordered_ctx C) fn s =
     run_blocks (SUC fuel) (ordered_ctx C) (ordered_fn fn) s \/
   frame_result_rel (run_blocks (SUC fuel) (ordered_ctx C) fn s)
     (run_blocks (SUC fuel) (ordered_ctx C) (ordered_fn fn) s)` by
    (irule make_ssa_order_run_blocks >>
     fs[make_ssa_params_in_range_def, is_param_opcode_iff, EVERY_MEM] >> metis_tac[]) >>
  metis_tac[frame_result_rel_trans]
QED

Theorem make_ssa_order_ctx_run_context:
  ctx_invoke_param_arity_ok C /\
  EVERY (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn) C.ctx_functions /\
  (!name fn. C.ctx_entry = SOME name /\
    lookup_function name C.ctx_functions = SOME fn ==> entry_fn_no_params fn) ==>
  run_context fuel C vs = run_context fuel (ordered_ctx C) vs \/
  frame_result_rel (run_context fuel C vs) (run_context fuel (ordered_ctx C) vs)
Proof
  strip_tac >> simp[run_context_def, lookup_function_map] >>
  Cases_on `C.ctx_entry` >> simp[] >>
  Cases_on `lookup_function x C.ctx_functions` >> simp[] >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  simp[run_function_def] >>
  Cases_on `fn_entry_label fn` >> simp[] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  `entry_fn_no_params fn` by metis_tac[] >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `!s. make_ssa_params_in_range fn s` by
    metis_tac[make_ssa_no_entry_params_in_range] >>
  mp_tac (Q.INST [`C` |-> `C`] make_ssa_order_ctx_run_blocks) >> simp[] >>
  disch_then (qspecl_then [`fuel`, `fn`,
     `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`] mp_tac) >>
  simp[]
QED
