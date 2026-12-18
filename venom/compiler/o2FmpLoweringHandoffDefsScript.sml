Theory o2FmpLoweringHandoffDefs
Ancestors
  o2MiddleStretchDefs o2PassContract o1PassContract fmpStageRel
  fmpLowerSequenceExec o1LowerDloadRelocationKernel o1LowerDloadShared
  ptrDiscipline contextCodegenRel o1PassLift venomExecSemantics venomInst
  venomState passSimulationDefs finite_map list option

(* Read a flag from a function's optional FMP signature. *)
Definition fmp_sig_flag_def:
  fmp_sig_flag (P : fmp_signature -> bool) (fn : ir_function) =
    case fn.fn_fmp_signature of SOME sig => P sig | NONE => F
End

(* Install the raw FMP and gas readings in the source root. *)
Definition fmp_src_root_def:
  fmp_src_root (vs' : venom_state) fmp gs =
    vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp; vs_gas_readings := gs |>
End

(* Source shape, static invariants and callee-first order. *)
Definition fmp_stage_input_def:
  fmp_stage_input D X vs <=>
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
                all_reachable fn /\ fn_defs_reach_uses fn /\
                fn_phis_cover_preds fn /\ ssa_form fn) X.ctx_functions /\
    o1_static_inv D X vs /\
    ?names. callee_first names X.ctx_functions
End

(* Source and target context conditions and the initial states' FMP bounds. *)
Definition fmp_stretch_root_def:
  fmp_stretch_root D X X' vs' fmp eom <=>
    dead_wf D /\ o1_ctx_shape_at ShapeO2 X /\ X'.ctx_entry = X.ctx_entry /\
    o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
    code_layout_valid vs' /\
    (!gs. fmp_stage_input D X (fmp_src_root vs' fmp gs)) /\
    fmp_variant_room (SOME fmp) X' vs' /\
    max_live_eom X = SOME eom /\ max_live_eom X' = SOME eom
End

(* Pair saved frames up to their gas-reading lists. *)
Definition stack_gas_variant_def:
  stack_gas_variant stk stk' <=>
    LIST_REL (\f f'. f' = f with cf_state :=
                (f.cf_state with vs_gas_readings := f'.cf_state.vs_gas_readings))
      stk stk'
End

(* A floor bounds the runner, sites and the bottom frame's block end. *)
Definition fmp_stretch_floor_def:
  fmp_stretch_floor sm raw0 lo eom (stk : call_frame list) (raw_fmp : bytes32)
      (fl : num option) <=>
    (stk = [] ==> fl = NONE) /\
    case fl of
      NONE => sm = FEMPTY
    | SOME seed =>
        stk <> [] /\ seed <= raw0 /\ seed <= lo /\
        fmp_sites_ok sm seed raw0 lo raw_fmp /\
        (eom <= seed \/
         ?ending. FLOOKUP (LAST stk).cf_fn.fn_bb_eom
                    (LAST stk).cf_state.vs_current_bb = SOME ending /\
                  ending <= seed)
End

(* Relate entry states, inherited sites, parameters and the floor. *)
Definition fmp_stretch_entry_def:
  fmp_stretch_entry D X vs vs' fmp eom sm lo stk PG G tn p fl g g' ei s t <=>
    let fmp0 = w2n vs'.vs_initial_fmp in
    let raw0 = w2n fmp in
    let n = LENGTH (fn_user_param_insts g) in
      (vs.vs_gas_readings = p ++ s.vs_gas_readings \/
       s.vs_gas_readings = [] /\ isPREFIX vs.vs_gas_readings p /\
       EVERY ($= 0w) (DROP (LENGTH vs.vs_gas_readings) p)) /\
      (!gs. ?stk_gs. stack_gas_variant stk stk_gs /\
             frame_reachable F (vs with vs_gas_readings := p ++ gs) X stk_gs
               PG G tn g ei (s with vs_gas_readings := gs)) /\
      active_inst g ei s /\
      fn_entry_state g s /\ fn_entry_state g' t /\
      w2n t.vs_initial_fmp = fmp0 /\
      (fn_is_context_entry X g ==> lo = fmp0) /\
      n <= LENGTH s.vs_params /\ n <= LENGTH t.vs_params /\
      (~fn_is_context_entry X g ==> LENGTH s.vs_params = n) /\
      (fn_is_context_entry X g ==> s.vs_params = t.vs_params) /\
      (!k. k < n ==>
           fmp_value_rel sm (if k < LENGTH PG then EL k PG else NONE) {}
             (EL k s.vs_params) (EL k t.vs_params)) /\
      (fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' ==>
         n < LENGTH t.vs_params /\ EL n t.vs_params = n2w lo) /\
      (fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' ==> fl <> NONE) /\
      fmp_frontier_rel (case fl of NONE => fmp0 | SOME seed => seed)
        raw0 lo s.vs_fmp /\
      fmp_stretch_floor sm raw0 lo eom stk s.vs_fmp fl /\
      (!seed. fl = SOME seed ==> fmp0 <= seed) /\
      ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom fl)
        tn.t_mem s.vs_memory t.vs_memory /\
      ld_shared_agree D s.vs_call_ctx.cc_address tn
        (s with vs_gas_readings := t.vs_gas_readings) t /\
      s.vs_returndata = t.vs_returndata /\
      s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
      s.vs_block_ctx = t.vs_block_ctx /\ s.vs_labels = t.vs_labels /\
      s.vs_data_section = t.vs_data_section /\ s.vs_code = t.vs_code /\
      s.vs_prev_hashes = t.vs_prev_hashes
End

(* Relate internal returns, halts and aborts of the two runs. *)
Definition fmp_stretch_res_def:
  fmp_stretch_res D X vr eom sm fl stk g r r' <=>
    case (r, r') of
      (IntRet ir se, IntRet jr te) =>
        ?ri stk1 PG1 G1 tn1.
          ri.inst_opcode = RET /\ active_inst g ri se /\
          stack_gas_variant stk stk1 /\
          frame_reachable F vr X stk1 PG1 G1 tn1 g ri se /\
          jr.iret_values = ir.iret_values /\
          ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
          ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom fl)
            tn1.t_mem se.vs_memory te.vs_memory /\
          ld_shared_agree D se.vs_call_ctx.cc_address tn1 se te /\
          se.vs_returndata = te.vs_returndata
    | (Halt se, Halt te) => dead_result_rel D r r'
    | (Abort ab se, Abort ab' te) =>
        ab' = ab /\ se.vs_returndata = te.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
End

(* Choose one source reading list for all dead-request masks at a related entry. *)
Definition fmp_stretch_fn_rel_def:
  fmp_stretch_fn_rel X X' vs' fmp eom g g' <=>
    !gs sm lo stk PG G tn p fl ei s t.
      ?rs. (t.vs_gas_readings = [] ==> rs = []) /\
        !D. fmp_stretch_root D X X' vs' fmp eom /\
            fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
              sm lo stk PG G tn p fl g g' ei s t ==>
           runs_rel
             (fmp_stretch_res D X (fmp_src_root vs' fmp (p ++ rs)) eom sm fl
                stk g)
             (\fuel. run_blocks fuel X g (s with vs_gas_readings := rs))
             (\fuel. run_blocks fuel X' g' t)
End

(* Relate the user arity, target signature and runs of a callee. *)
Definition fmp_callee_summary_def:
  fmp_callee_summary X X' vs' fmp eom g g' <=>
    LENGTH (fn_user_param_insts g') = LENGTH (fn_user_param_insts g) /\
    (?sig. g'.fn_fmp_signature = SOME sig /\ ~sig.fms_publishes) /\
    fmp_stretch_fn_rel X X' vs' fmp eom g g'
End

(* Give a summary for each source call target with a source function. *)
Definition fmp_stretch_callees_def:
  fmp_stretch_callees X X' vs' fmp eom fn <=>
    !nm g. MEM nm (fn_invoke_targets fn) /\
           lookup_function nm X.ctx_functions = SOME g ==>
      ?g'. lookup_function nm X'.ctx_functions = SOME g' /\
           fmp_callee_summary X X' vs' fmp eom g g'
End

(* Relate the observation's entry and callee conventions to the target context. *)
Definition fmp_lowering_view_def:
  fmp_lowering_view X' fn (observed : compilation_unit) <=>
    observed.cu_context.ctx_entry = X'.ctx_entry /\
    !nm h'. MEM nm (fn_invoke_targets fn) /\
            lookup_function nm X'.ctx_functions = SOME h' ==>
      ?h. lookup_function nm observed.cu_context.ctx_functions = SOME h /\
          h.fn_fmp_signature = h'.fn_fmp_signature /\
          LENGTH (fn_user_param_insts h) = LENGTH (fn_user_param_insts h') /\
          h.fn_call_abi.ica_has_memory_return_buffer =
            h'.fn_call_abi.ica_has_memory_return_buffer /\
          !sig. h'.fn_fmp_signature = SOME sig ==>
                fmp_seal_layout_matches_fn h' sig /\
                fmp_expected_user_return_arity sig h =
                  fmp_expected_user_return_arity sig h'
End
