Theory o2RunKeepBoundary
Ancestors
  o2PtrRunDriver o2PtrRow ptrDiscipline contextCodegenRel stateFrame
  venomInst venomState venomExecSemantics finite_map list pred_set

Definition keep2_state_agrees_def:
  keep2_state_agrees fn fn' s t <=>
    execution_frame (s with vs_gas_readings := []) =
      execution_frame (t with vs_gas_readings := []) /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
    DRESTRICT t.vs_vars (set (fn_ir_vars fn) INTER set (fn_ir_vars fn')) =
      DRESTRICT s.vs_vars (set (fn_ir_vars fn) INTER set (fn_ir_vars fn'))
End

Definition keep2_ghosts_def:
  keep2_ghosts fn fn' G tn G' tn' <=>
    (!v. FLOOKUP G' v = if MEM v (fn_ir_vars fn') then FLOOKUP G v else NONE) /\
    (!v. MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn') ==>
         FLOOKUP tn'.t_var v = FLOOKUP tn.t_var v) /\
    (!v. MEM v (fn_ir_vars fn') /\ ~MEM v (fn_ir_vars fn) ==>
         op_taint tn' (Var v) = {}) /\
    (!v. ~MEM v (fn_ir_vars fn') ==> FLOOKUP tn'.t_var v = NONE) /\
    tn' with t_var := FEMPTY = tn with t_var := FEMPTY
End

Definition keep2_frames_agree_def:
  keep2_frames_agree C' paired stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    fn' = fn with fn_blocks := fn'.fn_blocks /\ active_inst fn' j t /\
    PG = PG' /\ keep2_ghosts fn fn' G tn G' tn' /\ keep2_state_agrees fn fn' s t /\
    LIST_REL
      (\f f'. lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME f'.cf_fn /\
        f'.cf_fn = f.cf_fn with fn_blocks := f'.cf_fn.fn_blocks /\
        paired f.cf_inst f'.cf_inst /\
        active_inst f'.cf_fn f'.cf_inst f'.cf_state /\
        f.cf_params = f'.cf_params /\
        keep2_ghosts f.cf_fn f'.cf_fn f.cf_prov (entry_taint with t_var := f.cf_tvar)
          f'.cf_prov (entry_taint with t_var := f'.cf_tvar) /\
        keep2_state_agrees f.cf_fn f'.cf_fn f.cf_state f'.cf_state) stk stk'
End

Definition keep2_pair_def:
  keep2_pair C' paired stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    paired i j /\ keep2_frames_agree C' paired stk PG G tn fn i s stk' PG' G' tn' fn' j t
End

Definition keep_paired_def:
  keep_paired (i:instruction) (j:instruction) <=> j.inst_id = i.inst_id
End

Definition keep_deleted_def:
  keep_deleted C' fn inst <=>
    !fn'. lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
          ~MEM inst (fn_insts fn')
End

Definition stop_transfer_prefix_def:
  stop_transfer_prefix Q vs C paired deleted B <=>
    !stk PG G tn fn i s stk' PG' G' tn' fn' j t bb k.
      frame_reachable_while F Q vs C stk PG G tn fn i s /\
      decode_stop G tn fn s /\ active_inst fn' j t /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions /\
      paired (EL k bb.bb_instructions) j /\
      (!p. s.vs_inst_idx <= p /\ p < k ==> deleted fn (EL p bb.bb_instructions)) /\
      B stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
      decode_stop G' tn' fn' t
End
