Theory ptrDisciplineCut
Ancestors ptrDiscipline venomState list pred_set

Definition gas_cut_def:
  gas_cut n (vs:venom_state) (s:venom_state) <=>
    LENGTH vs.vs_gas_readings < n + LENGTH s.vs_gas_readings
End

(* ptr_discipline's clauses, each per-state one guarded by the cut. *)
Definition ptr_discipline_upto_def:
  ptr_discipline_upto retaint (lo:num) n ctx vs <=>
    lo <= vs.vs_alloca_next /\
    (?P. EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
           ctx.ctx_functions) /\
    !stk PG G tn fn inst s.
      frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
        vs ctx stk PG G tn fn inst s /\ gas_cut n vs s ==>
      (ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
      allocas_from lo s /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp s)
End

(* taint_within's request clause and its halt clause (final_taint
   inlined), guarded by the cut at the pre-step state. *)
Definition taint_within_upto_def:
  taint_within_upto retaint D n ctx vs <=>
    (!stk PG G tn fn inst s fuel s'.
       frame_reachable retaint vs ctx stk PG G tn fn inst s /\ gas_cut n vs s /\
       active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
       step_inst fuel ctx inst s = OK s' /\
       LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
       tn.t_stor SUBSET
         D.d_stor s.vs_call_ctx.cc_address
           (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
       tn.t_trans SUBSET
         D.d_trans s.vs_call_ctx.cc_address
           (s.vs_transient s.vs_call_ctx.cc_address)) /\
    (!stk PG G tn fn inst s fuel s_h.
       frame_reachable retaint vs ctx stk PG G tn fn inst s /\ gas_cut n vs s /\
       active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
       step_inst fuel ctx inst s = Halt s_h ==>
       (step_taint inst s s_h tn).t_stor SUBSET
         D.d_stor s_h.vs_call_ctx.cc_address
           (s_h.vs_accounts s_h.vs_call_ctx.cc_address).storage /\
       (step_taint inst s s_h tn).t_trans SUBSET
         D.d_trans s_h.vs_call_ctx.cc_address
           (s_h.vs_transient s_h.vs_call_ctx.cc_address) /\
       (step_taint inst s s_h tn).t_imm SUBSET D.d_imm s_h.vs_immutables /\
       ret_taint tn inst s SUBSET D.d_ret s_h.vs_returndata)
End

Overload ptr_discipline_upto[inferior] = ``ptr_discipline_upto F``
Overload taint_within_upto[inferior] = ``taint_within_upto F``

Definition request_cut_def:
  request_cut (k:num) (s:venom_state) <=> LENGTH s.vs_requests <= k
End

(* ptr_discipline_upto with the request cut in place of the gas cut. *)
Definition ptr_discipline_rq_upto_def:
  ptr_discipline_rq_upto retaint (lo:num) k ctx vs <=>
    lo <= vs.vs_alloca_next /\
    (?P. EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
           ctx.ctx_functions) /\
    !stk PG G tn fn inst s.
      frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
        vs ctx stk PG G tn fn inst s /\ request_cut k s ==>
      (ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
      allocas_from lo s /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp s)
End

(* taint_within_upto with the request cut, at the pre-step state, in place
   of the gas cut.  The state making the k-th request is inside the cut, so
   that request's storage taint is dead. *)
Definition taint_within_rq_upto_def:
  taint_within_rq_upto retaint D k ctx vs <=>
    (!stk PG G tn fn inst s fuel s'.
       frame_reachable retaint vs ctx stk PG G tn fn inst s /\ request_cut k s /\
       active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
       step_inst fuel ctx inst s = OK s' /\
       LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
       tn.t_stor SUBSET
         D.d_stor s.vs_call_ctx.cc_address
           (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
       tn.t_trans SUBSET
         D.d_trans s.vs_call_ctx.cc_address
           (s.vs_transient s.vs_call_ctx.cc_address)) /\
    (!stk PG G tn fn inst s fuel s_h.
       frame_reachable retaint vs ctx stk PG G tn fn inst s /\ request_cut k s /\
       active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
       step_inst fuel ctx inst s = Halt s_h ==>
       (step_taint inst s s_h tn).t_stor SUBSET
         D.d_stor s_h.vs_call_ctx.cc_address
           (s_h.vs_accounts s_h.vs_call_ctx.cc_address).storage /\
       (step_taint inst s s_h tn).t_trans SUBSET
         D.d_trans s_h.vs_call_ctx.cc_address
           (s_h.vs_transient s_h.vs_call_ctx.cc_address) /\
       (step_taint inst s s_h tn).t_imm SUBSET D.d_imm s_h.vs_immutables /\
       ret_taint tn inst s SUBSET D.d_ret s_h.vs_returndata)
End

Overload ptr_discipline_rq_upto[inferior] = ``ptr_discipline_rq_upto F``
Overload taint_within_rq_upto[inferior] = ``taint_within_rq_upto F``
