Theory functionInlinerScopedCountDefs
Ancestors
  functionInlinerRestoreContract functionInlinerSiteReachSync
  functionInlinerSiteInv o2FunctionInlinerContract o2PtrRow o2PtrRowBase
  functionInlinerScopedRoom taintAgreeReadWindow loweringCallBudgetHistory contextCodegenRel

(* Diagnostic replay only. This theory is never included in a member. *)

Definition inl_restore_interior_at_def:
  inl_restore_interior_at fn s <=>
    ?opening a mids closing r bb.
      extend_restore_ok fn.fn_blocks opening a mids closing r /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      s.vs_inst_idx < LENGTH bb.bb_instructions /\
      inl_restore_inside opening a mids closing r bb s.vs_inst_idx
End

Definition inl_reach_live_ghost_def:
  inl_reach_live_ghost discarded sites dyn f tG tv <=>
    !v. v IN FDOM f.if_state.vs_vars /\ v NOTIN discarded ==>
      inl_reach_prov sites dyn (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v)
        (FLOOKUP tG (f.if_var v)) /\
      op_taint (entry_taint with t_var := tv) (Var (f.if_var v)) SUBSET
      op_taint (entry_taint with t_var := f.if_tvar) (Var v)
End

Definition lower_budget_entry_point_def:
  lower_budget_entry_point vs C p <=>
    ?name lbl.
      ~vs.vs_halted /\ C.ctx_entry = SOME name /\
      lookup_function name C.ctx_functions = SOME p.bp_fn /\
      fn_entry_label p.bp_fn = SOME lbl /\
      enters_block p.bp_fn
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) p.bp_state /\
      p.bp_stack = [] /\ p.bp_params = [] /\ p.bp_prov = FEMPTY /\
      p.bp_taint = entry_taint
End

Definition lower_event_obeys_def:
  lower_event_obeys Q ev <=>
    case ev of
      BudgetStep _ p i _ _ _ => Q p.bp_prov p.bp_taint p.bp_fn i p.bp_state
    | BudgetCall _ p i _ _ _ => Q p.bp_prov p.bp_taint p.bp_fn i p.bp_state
    | BudgetReturn _ p i _ _ _ _ _ => Q p.bp_prov p.bp_taint p.bp_fn i p.bp_state
End

Definition inliner_code_pred_def:
  inliner_code_pred ShapeO1 = fn_ptr_ok /\
  inliner_code_pred ShapeO2 = o2_ptr_ok
End

Definition inliner_fn_row_def:
  inliner_fn_row ShapeO1 P fn =
    (fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) /\
  inliner_fn_row ShapeO2 P fn =
    (fn_defs_reach_uses fn /\ o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
     ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn))
End

Definition inliner_ptr_row_at_def:
  inliner_ptr_row_at shape C <=>
    ?P W. (!nm. W nm SUBSET P nm) /\ EVERY (inliner_fn_row shape P) C.ctx_functions /\
          inline_ptr_ok P W (reachable_ctx C)
End

Definition inliner_site_inv_at_def:
  inliner_site_inv_at shape D C vs ist <=>
    inliner_shape_ok_at shape C /\
    reserved_intervals_wf C.ctx_global_reserved /\ mem_inv raw_mem_ok C vs /\
    mem_inv (\ctx fn inst s.
      inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
      cut_safe_decode_read_at fn inst s) C vs /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    (?lo. fixed_region_reserved lo C /\ ptr_discipline_of F (inliner_code_pred shape) lo C vs /\
          inliner_uncut_rfp_checked lo C vs /\
          !stk PG G tn fn inst s.
            frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
              vs C stk PG G tn fn inst s /\ ~cut_safe_decode_stop G tn fn s ==>
            ptr_state_ok lo G tn fn inst s) /\
    taint_within F D C vs /\ fmp_free_ctx C /\ mem_inv dload_offset_ok C vs /\
    inliner_ptr_row_at shape C /\
    EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    inliner_site_fresh C ist
End

(* Owed support, stated only for the diagnostic ancestry. *)
Theorem inl_cut_safe_decode_stop_position:
  cut_safe_decode_stop G tn fn s ==> inl_room_decoder_position fn s
Proof
  cheat
QED
