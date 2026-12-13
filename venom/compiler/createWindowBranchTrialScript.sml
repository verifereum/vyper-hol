Theory createWindowBranchTrial
Ancestors
  createWindowTrial ptrDiscipline venomEffects venomInst venomState venomExecSemantics
  finite_map list pred_set

Definition window_successor_def:
  window_successor tv x w l <=>
    is_terminator x.inst_opcode /\
    if DISJOINT tv (set (inst_uses x)) then
      ?w'. step_inst_base x w = OK w' /\ w'.vs_current_bb = l
    else MEM l (get_successors x)
End

Inductive branch_create_window:
[~start:]
  (!cont fn PG s G0 tn0 bb c.
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb s.vs_inst_idx = SOME c /\
     MEM c.inst_opcode [CREATE; CREATE2] ==>
     branch_create_window cont fn PG s G0 tn0
       (set c.inst_outputs) (read_effects c.inst_opcode)
       (window_write_effects c.inst_opcode)
       (DRESTRICT G0 (COMPL (set c.inst_outputs)))
       (tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set c.inst_outputs)))
       (s with <|vs_inst_idx := SUC s.vs_inst_idx;
                 vs_vars := DRESTRICT s.vs_vars (COMPL (set c.inst_outputs))|>))
[~skip:]
  (!cont fn PG s G0 tn0 tv tr tw G tn w bb x.
     branch_create_window cont fn PG s G0 tn0 tv tr tw G tn w /\ cont G tn fn w /\
     lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb w.vs_inst_idx = SOME x /\
     ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
     window_dependent tv tr tw x /\
     (x.inst_outputs <> [] \/ read_effects x.inst_opcode <> empty_effects \/
      window_write_effects x.inst_opcode <> empty_effects) ==>
     branch_create_window cont fn PG s G0 tn0
       (tv UNION set x.inst_outputs)
       (tr UNION read_effects x.inst_opcode)
       (tw UNION window_write_effects x.inst_opcode)
       (DRESTRICT G (COMPL (set x.inst_outputs)))
       (tn with t_var := DRESTRICT tn.t_var (COMPL (set x.inst_outputs)))
       (w with <|vs_inst_idx := SUC w.vs_inst_idx;
                 vs_vars := DRESTRICT w.vs_vars (COMPL (set x.inst_outputs))|>))
[~step:]
  (!cont fn PG s G0 tn0 tv tr tw G tn w bb x w'.
     branch_create_window cont fn PG s G0 tn0 tv tr tw G tn w /\ cont G tn fn w /\
     lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb w.vs_inst_idx = SOME x /\
     ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
     ~window_dependent tv tr tw x /\
     step_inst_base x w = OK w' ==>
     branch_create_window cont fn PG s G0 tn0 (tv DIFF set x.inst_outputs) tr tw
       (step_prov PG G x w') (step_taint x w w' tn)
       (w' with vs_inst_idx := SUC w.vs_inst_idx))
[~succ:]
  (!cont fn PG s G0 tn0 tv tr tw G tn w bb x l bb' w1 skipped tn'.
     branch_create_window cont fn PG s G0 tn0 tv tr tw G tn w /\ cont G tn fn w /\
     lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb w.vs_inst_idx = SOME x /\
     window_successor tv x w l /\ lookup_block l fn.fn_blocks = SOME bb' /\
     window_eval_phis tv w.vs_current_bb (jump_to l w) bb'.bb_instructions = OK w1 /\
     skipped = window_phi_skipped tv w.vs_current_bb bb'.bb_instructions /\
     tn' = entry_taint_vars fn (jump_to l w) tn ==>
     branch_create_window cont fn PG s G0 tn0
       ((tv DIFF phi_outputs bb'.bb_instructions) UNION skipped) tr tw
       (DRESTRICT (entry_prov fn (jump_to l w) G) (COMPL skipped))
       (tn' with t_var := DRESTRICT tn'.t_var (COMPL skipped))
       (w1 with <|vs_inst_idx := phi_prefix_length bb'.bb_instructions;
                  vs_vars := DRESTRICT w1.vs_vars (COMPL skipped)|>))
End

(* Q holds at every instruction the window of the create at s steps. *)
Definition branch_create_window_ok_def:
  branch_create_window_ok Q cont fn PG G0 tn0 s <=>
    !tv tr tw G tn w bb x.
      branch_create_window cont fn PG s G0 tn0 tv tr tw G tn w /\
      lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb w.vs_inst_idx = SOME x /\
      ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
      ~window_dependent tv tr tw x ==>
      Q G tn fn x w
End

(* Every reachable create inside the cut has its window, stopped as
   ptr_discipline is at decode_stop: what it steps meets the memory fact
   M and the pointer facts at lo, with the create's own ghosts. *)
Definition branch_create_windows_ok_def:
  branch_create_windows_ok cut M lo ctx vs <=>
    !stk PG G tn fn inst s.
      frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
        vs ctx stk PG G tn fn inst s /\
      cut s /\ MEM inst.inst_opcode [CREATE; CREATE2] ==>
      branch_create_window_ok
        (\G tn fn x w. M ctx fn x w /\
           (ptr_state_ok lo G tn fn x w \/ decode_stop G tn fn w))
        (\G tn fn w. ~decode_stop G tn fn w)
        fn PG G tn s
End
