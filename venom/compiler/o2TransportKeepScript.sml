Theory o2TransportKeep
Ancestors
  o2TransportDriver o2FramePullbackTrial dftRunRel o1PassContract ptrDiscipline stateFrame
  removeUnusedDefs contextCodegenRel venomState venomInst finite_map list

Definition keep_deleted_def:
  keep_deleted C' fn inst <=>
    !fn'. lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
          ~MEM inst (fn_insts fn')
End

Definition keep_state_agrees_def:
  keep_state_agrees fn' s t <=>
    execution_frame (s with vs_gas_readings := []) =
      execution_frame (t with vs_gas_readings := []) /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
    DRESTRICT t.vs_vars (set (fn_ir_vars fn')) =
      DRESTRICT s.vs_vars (set (fn_ir_vars fn'))
End

Definition keep_ghosts_def:
  keep_ghosts fn' G tn G' tn' <=>
    (!v. FLOOKUP G' v = if MEM v (fn_ir_vars fn') then FLOOKUP G v else NONE) /\
    tn'.t_var = DRESTRICT tn.t_var (set (fn_ir_vars fn')) /\
    tn' with t_var := FEMPTY = tn with t_var := FEMPTY
End

Definition keep_frames_agree_def:
  keep_frames_agree C' paired stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' j t /\
    PG = PG' /\ keep_ghosts fn' G tn G' tn' /\ keep_state_agrees fn' s t /\
    LIST_REL
      (\f f'. lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME f'.cf_fn /\
        paired f.cf_inst f'.cf_inst /\
        active_inst f'.cf_fn f'.cf_inst f'.cf_state /\
        f.cf_params = f'.cf_params /\
        keep_ghosts f'.cf_fn f.cf_prov (entry_taint with t_var := f.cf_tvar)
          f'.cf_prov (entry_taint with t_var := f'.cf_tvar) /\
        keep_state_agrees f'.cf_fn f.cf_state f'.cf_state) stk stk'
End

Definition keep_pair_def:
  keep_pair C' paired stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    paired i j /\ keep_frames_agree C' paired stk PG G tn fn i s stk' PG' G' tn' fn' j t
End
