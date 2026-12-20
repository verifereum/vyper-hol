Theory o2MiddleStretchDefs
Ancestors
  o1FnScheduleDecomp fmpPruneSim o1PassLift dftRunRel dftGasFromListTraceDefs
  codegenRel stateFrame passSimulationDefs gasEventPadding gasEvents gasCount
  venomExecSemantics venomInst venomState words list

(* The per-function contract for positions 39--55 of the O2 walk. *)
Definition mid_frame_eq_def:
  mid_frame_eq s t <=>
    (!j. read_byte j t.vs_memory = read_byte j s.vs_memory) /\
    execution_frame (fmp_prune_normalize (t with vs_memory := s.vs_memory)) =
      execution_frame (fmp_prune_normalize s)
End

Definition mid_res_def:
  mid_res r r' <=>
    case (r, r') of
      (IntRet ir s, IntRet ir' s') => ir' = ir /\ mid_frame_eq s s'
    | (Halt s, Halt s') => mid_frame_eq s s'
    | (Abort a s, Abort a' s') =>
        a' = a /\ s'.vs_returndata = s.vs_returndata /\
        s'.vs_requests = s.vs_requests
    | _ => F
End

Definition runs_rel_def:
  runs_rel R (run : num -> exec_result) (run' : num -> exec_result) <=>
    (!fuel. terminates (run fuel) ==>
       terminates (run' fuel) /\ R (run fuel) (run' fuel)) /\
    (!fuel'. terminates (run' fuel') ==>
       ?fuel. terminates (run fuel) /\ R (run fuel) (run' fuel'))
End

Definition frame_entry_ok_def:
  frame_entry_ok Row eom X g s <=>
    ctx_labels_bound X s.vs_labels /\
    LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\ eom < dimword (:256) /\
    !fuel. EVERY (\((p,d,id),f,i,t). p = [] ==> Row X f i t)
             (dftGasFromListTraceDefs$trace_function fuel X g s)
End

Definition mid_fn_rel_def:
  mid_fn_rel Guard del X X' g g' <=>
    let N = (\r. (?ir u. r = IntRet ir u) \/ (?u. r = Halt u)) in
    !s t. fn_entry_state g s /\ fn_entry_state g' t /\
          Guard X g s /\
          s.vs_params = t.vs_params /\
          s.vs_return_pc_token = t.vs_return_pc_token /\
          mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t /\
          (!fuel. gas_event_pad del (gas_events_blocks fuel X g s)
                    s.vs_gas_readings t.vs_gas_readings) /\
          (!fuel. N (run_blocks fuel X g s) ==>
             DROP (gas_count_blocks fuel X g s) s.vs_gas_readings =
             DROP (LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X g s)))
               t.vs_gas_readings) ==>
      runs_rel mid_res (\fuel. run_blocks fuel X g s)
                       (\fuel. run_blocks fuel X' g' t) /\
      (!fuel fuel'. N (run_blocks fuel X g s) /\ N (run_blocks fuel' X' g' t) ==>
         gas_events_blocks fuel' X' g' t =
           FILTER (\e. ~del e) (gas_events_blocks fuel X g s)) /\
      (!fuel. ?fuel' extra.
         gas_events_blocks fuel' X' g' t =
           FILTER (\e. ~del e) (gas_events_blocks fuel X g s) ++ extra)
End

Definition mid_contexts_agree_off_def:
  mid_contexts_agree_off X X' g <=>
    !h. h <> g ==>
      lookup_function h X.ctx_functions = lookup_function h X'.ctx_functions
End

Definition mid_callee_continuation_def:
  mid_callee_continuation X X' g R <=>
    mid_contexts_agree_off X X' g ==>
    !h callee s t fuel.
      R h /\ h <> g /\ lookup_function h X.ctx_functions = SOME callee /\
      lookup_function h X'.ctx_functions = SOME callee /\
      fn_entry_state callee s /\ fn_entry_state callee t /\
      s.vs_params = t.vs_params /\
      s.vs_return_pc_token = t.vs_return_pc_token /\
      mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t ==>
      let source = run_blocks fuel X callee
                     (s with vs_gas_readings := t.vs_gas_readings) in
      let target = run_blocks fuel X' callee t in
        (terminates source <=> terminates target) /\
        (terminates source ==> mid_res source target)
End

Definition ctx_with_fn_def:
  ctx_with_fn (X : venom_context) (fn' : ir_function) =
    X with ctx_functions := replace_fn fn'.fn_name fn' X.ctx_functions
End

Definition all_at_def:
  all_at (C : venom_context) (form : num -> string -> ir_function) j =
    C with ctx_functions := MAP (\g. form j g.fn_name) C.ctx_functions
End

Definition stretch_ctx_def:
  stretch_ctx C form p g = ctx_with_fn (all_at C form 56) (form p g)
End

Definition mid_position_def:
  mid_position C form Guard Del (p : num) <=>
    !g. MEM g (ctx_fn_names C) ==>
        mid_fn_rel Guard (Del g)
          (stretch_ctx C form (p - 1) g) (stretch_ctx C form p g)
          (form (p - 1) g) (form p g)
End
