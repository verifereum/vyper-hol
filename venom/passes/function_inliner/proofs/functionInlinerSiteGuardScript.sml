Theory functionInlinerSiteGuard
Ancestors
  functionInlinerSiteInv functionInlinerContract ptrDiscipline unitTransformDefs
  o1LowerDloadOccurrence
  venomExecSemantics contextCodegenRel venomInst venomState venomWf
  finite_map pred_set words list

Definition inliner_allocation_fits_def:
  inliner_allocation_fits vs C inst s <=>
    ((inst.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas inst.inst_id = NONE) ==>
     s.vs_alloca_next + alloca_size inst < dimword (:256) /\
     (ctx_has_dalloca C ==>
      s.vs_alloca_next + alloca_size inst <= w2n vs.vs_initial_fmp)) /\
    dalloca_no_wrap inst s
End

Inductive guarded_frame_reachable:
[~entry:]
  (!vs0 ctx name fn lbl inst s1.
     ctx.ctx_entry = SOME name /\
     lookup_function name ctx.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     enters_block fn
       (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s1 /\
     active_inst fn inst s1 /\
     vs0.vs_alloca_next < dimword (:256) /\
     (ctx_has_dalloca ctx ==> vs0.vs_alloca_next <= w2n vs0.vs_initial_fmp) ==>
     guarded_frame_reachable vs0 ctx [] [] FEMPTY entry_taint fn inst s1)
[~next:]
  (!vs0 ctx stk PG G tn fn inst inst' s s' fuel.
     guarded_frame_reachable vs0 ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
     inliner_allocation_fits vs0 ctx inst s /\
     ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = OK s' /\
     active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
     guarded_frame_reachable vs0 ctx stk PG (step_prov PG G inst s')
       (step_taint inst s s' tn) fn inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx))
[~block:]
  (!vs0 ctx stk PG G tn fn inst inst' s s' s1 fuel.
     guarded_frame_reachable vs0 ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
     inliner_allocation_fits vs0 ctx inst s /\
     is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
     guarded_frame_reachable vs0 ctx stk PG (entry_prov fn s' G)
       (entry_taint_vars fn s' tn) fn inst' s1)
[~call:]
  (!vs0 ctx stk PG G tn caller inv s nm ops callee args cs s1 inst.
     guarded_frame_reachable vs0 ctx stk PG G tn caller inv s /\
     active_inst caller inv s /\
     inliner_allocation_fits vs0 ctx inv s /\
     inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm ctx.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee inst s1 ==>
     guarded_frame_reachable vs0 ctx
       (<| cf_fn := caller; cf_inst := inv; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee inst s1)
[~ret:]
  (!vs0 ctx f stk PG G tn fn rinst s ret s_end s' inst' fuel.
     guarded_frame_reachable vs0 ctx (f::stk) PG G tn fn rinst s /\
     active_inst fn rinst s /\
     inliner_allocation_fits vs0 ctx rinst s /\
     step_inst fuel ctx rinst s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
       SOME s' /\
     active_inst f.cf_fn inst'
       (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     guarded_frame_reachable vs0 ctx stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx))
End

Theorem guarded_frame_reachable_plain:
  !vs C stk PG G tn fn inst s.
    guarded_frame_reachable vs C stk PG G tn fn inst s ==>
    frame_reachable vs C stk PG G tn fn inst s
Proof
  cheat
QED

Theorem frame_reachable_guarded:
  !vs C stk PG G tn fn inst s.
    EVERY wf_function C.ctx_functions /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
    frame_reachable vs C stk PG G tn fn inst s ==>
    guarded_frame_reachable vs C stk PG G tn fn inst s
Proof
  cheat
QED

Definition inliner_guarded_access_def:
  inliner_guarded_access lo C vs <=>
    lo <= vs.vs_alloca_next /\
    !stk PG G tn fn inst s.
      guarded_frame_reachable vs C stk PG G tn fn inst s ==>
      access_ok lo G fn inst s /\ taint_ok fn tn inst s /\
      allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s) /\
      (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) inst s)
End

Theorem guarded_frame_reachable_occurrence_annotation:
  !vs C lo stk PG G tn fn inst s.
    vs.vs_allocas = FEMPTY /\
    (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
    inliner_guarded_access lo C vs /\
    guarded_frame_reachable vs C stk PG G tn fn inst s ==>
    ?n a U B HP H.
      occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
      occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s
Proof
  cheat
QED

Definition inliner_guarded_final_taint_def:
  inliner_guarded_final_taint vs C t tt R <=>
    ?stk PG G tn fn inst s fuel.
      guarded_frame_reachable vs C stk PG G tn fn inst s /\
      active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
      step_inst fuel C inst s = Halt t /\
      tt = step_taint inst s t tn /\ R = ret_taint tn inst s
End

Definition inliner_guarded_taint_def:
  inliner_guarded_taint D C vs <=>
    (!stk PG G tn fn inst s fuel t.
       guarded_frame_reachable vs C stk PG G tn fn inst s /\
       active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
       step_inst fuel C inst s = OK t /\ LENGTH s.vs_requests < LENGTH t.vs_requests ==>
       tn.t_stor SUBSET
         D.d_stor s.vs_call_ctx.cc_address
           (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
       tn.t_trans SUBSET
         D.d_trans s.vs_call_ctx.cc_address
           (s.vs_transient s.vs_call_ctx.cc_address)) /\
    (!t tt R.
       inliner_guarded_final_taint vs C t tt R ==>
       tt.t_stor SUBSET
         D.d_stor t.vs_call_ctx.cc_address
           (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
       tt.t_trans SUBSET
         D.d_trans t.vs_call_ctx.cc_address
           (t.vs_transient t.vs_call_ctx.cc_address) /\
       tt.t_imm SUBSET D.d_imm t.vs_immutables /\
       R SUBSET D.d_ret t.vs_returndata)
End

Definition inliner_guarded_site_inv_def:
  inliner_guarded_site_inv D C vs ist <=>
    inliner_shape_ok C /\ reserved_intervals_wf C.ctx_global_reserved /\
    (?name fn lbl. C.ctx_entry = SOME name /\
         lookup_function name C.ctx_functions = SOME fn /\
         fn_entry_label fn = SOME lbl) /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    (?lo. fixed_region_reserved lo C /\ inliner_guarded_access lo C vs) /\
    inliner_guarded_taint D C vs /\ fmp_free_ctx C /\
    (!stk PG G tn fn inst s.
       guarded_frame_reachable vs C stk PG G tn fn inst s ==>
       s.vs_alloca_next < dimword (:256) /\ inst_mem_ok_in_fn fn inst s /\
       w2n s.vs_initial_fmp <= w2n s.vs_fmp /\ dload_offset_ok C fn inst s) /\
    (?P W. (!nm. W nm SUBSET P nm) /\
           EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
             C.ctx_functions /\ inline_ptr_ok P W (reachable_ctx C)) /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    inliner_site_fresh C ist
End

Theorem inliner_site_inv_guarded:
  !D C vs ist.
    inliner_site_inv D C vs ist ==> inliner_guarded_site_inv D C vs ist
Proof
  cheat
QED

Theorem inliner_guarded_site_inv_full:
  !D C vs ist.
    inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C ==>
    inliner_site_inv D C vs ist
Proof
  cheat
QED
