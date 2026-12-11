(*
 *   fmp_stage_result  - related exec_block results
 *   fmp_invoke_sim    - an INVOKE step is simulated
 *)
Theory fmpStageRelWithMarks
Ancestors
  fmpStageRel fmpStageReclaimSound venomPassDispatcher

(* Why: what exec_block of a related point gives, as run_blocks and the
   INVOKE step consume it: a halt or abort related by dead_result_rel; a
   RET at a related point, returning the same values (they carry no
   provenance, so the relation makes them equal) in its unchanged state;
   or a jump from a related point, past its restores, to the same block. *)
Definition fmp_stage_result_def:
  fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r r' <=>
    case r of
      Halt se => dead_result_rel D r r'
    | Abort ab se => dead_result_rel D r r' /\
        (ab = Revert_abort /\ se.vs_returndata = [] ==>
         !ab' te. r' = Abort ab' te ==> te.vs_returndata = []) /\
        !ab' te. r' = Abort ab' te ==>
          LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | Error e => F
    | IntRet ir se =>
        ?ri sr G tn sm lo tr fn' ri' kr jr.
          ri.inst_opcode = RET /\ active_inst fn ri sr /\
          frame_reachable vs C stk PG G tn fn ri sr /\
          fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sr lo tr ts /\
          lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
          active_inst fn' ri' tr /\
          step_inst kr C ri sr = IntRet ir se /\ se = sr /\
          step_inst kr C' ri' tr = IntRet jr tr /\ r' = IntRet jr tr /\
          jr.iret_values = ir.iret_values /\
          ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE
    | OK se =>
        ?bi sb G tn sm lo tb fn' bi' kb te.
          MEM bi.inst_opcode [JMP; JNZ; DJMP] /\ active_inst fn bi sb /\
          frame_reachable vs C stk PG G tn fn bi sb /\
          fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
          lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
          active_inst fn' bi' tb /\
          step_inst kb C bi sb = OK se /\ step_inst kb C' bi' tb = OK te /\
          r' = OK te /\ ~se.vs_halted /\ ~te.vs_halted /\
          se.vs_current_bb = te.vs_current_bb /\
          se.vs_prev_bb = te.vs_prev_bb
End

(* Why: the INVOKE case of the runner induction (run_defs_ind's step_inst
   predicate): from a related point past the INVOKE's restores, the target
   INVOKE matches the source one, returning to a related point with the
   same runner, on the source's fuel; the site map may change across the
   call. *)
Definition fmp_invoke_sim_def:
  fmp_invoke_sim rpolicy D C C' vs vs' fmp eom k inv s <=>
    !stk PG G tn fn sm lo t ts fn' inv' r.
      fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ ~s.vs_halted /\
      frame_reachable vs C stk PG G tn fn inv s /\ active_inst fn inv s /\
      inv.inst_opcode = INVOKE /\
      fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom T
        stk PG G tn fn s lo t ts /\
      lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
      active_inst fn' inv' t /\
      step_inst k C inv s = r /\ terminates r ==>
      ?r'.
        step_inst k C' inv' t = r' /\
        case r of
          OK s1 =>
            ?t1 tn1 next sm1.
              r' = OK t1 /\
              active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              frame_reachable vs C stk PG
                (DRESTRICT G (COMPL (set inv.inst_outputs))) tn1 fn next
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              fmp_stage_rel D C' sm1 (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
                stk PG (DRESTRICT G (COMPL (set inv.inst_outputs))) tn1 fn
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
                (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
        | Halt se => dead_result_rel D r r'
        | Abort ab se => dead_result_rel D r r' /\
            (ab = Revert_abort /\ se.vs_returndata = [] ==>
             !ab' te. r' = Abort ab' te ==> te.vs_returndata = []) /\
            !ab' te. r' = Abort ab' te ==>
              LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
        | _ => F
End
