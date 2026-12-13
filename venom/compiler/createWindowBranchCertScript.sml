Theory createWindowBranchCert
Ancestors
  createWindowBranchTrial createWindowTrial venomInst venomState venomEffects
  venomExecSemantics ptrDiscipline finite_map pred_set

Definition branch_window_inst_def:
  branch_window_inst fn w =
    OPTION_BIND (lookup_block w.vs_current_bb fn.fn_blocks)
      (\bb. get_instruction bb w.vs_inst_idx)
End

(* A finite certificate checks all candidate successors. It does not use
   the decode-stop cut, and so implies safety with that cut as well. *)
Definition branch_window_cert_def:
  (branch_window_cert Q fn PG 0 tv tr tw G tn w <=> F) /\
  (branch_window_cert Q fn PG (SUC n) tv tr tw G tn w <=>
    DISJOINT tv (FDOM w.vs_vars) /\
    case branch_window_inst fn w of
      NONE => T
    | SOME x =>
      if is_terminator x.inst_opcode then
        !l bb w1.
          window_successor tv x w l /\ lookup_block l fn.fn_blocks = SOME bb /\
          window_eval_phis tv w.vs_current_bb (jump_to l w) bb.bb_instructions = OK w1 ==>
          let phis = bb.bb_instructions in
          let dropped = window_phi_skipped tv w.vs_current_bb phis in
          let tn' = entry_taint_vars fn (jump_to l w) tn in
          branch_window_cert Q fn PG n ((tv DIFF phi_outputs phis) UNION dropped) tr tw
            (DRESTRICT (entry_prov fn (jump_to l w) G) (COMPL dropped))
            (tn' with t_var := DRESTRICT tn'.t_var (COMPL dropped))
            (w1 with <|vs_inst_idx := phi_prefix_length phis;
                      vs_vars := DRESTRICT w1.vs_vars (COMPL dropped)|>)
      else if is_pseudo x.inst_opcode then T
      else if window_dependent tv tr tw x then
        x.inst_outputs <> [] \/ read_effects x.inst_opcode <> empty_effects \/
        window_write_effects x.inst_opcode <> empty_effects ==>
        branch_window_cert Q fn PG n
          (tv UNION set x.inst_outputs) (tr UNION read_effects x.inst_opcode)
          (tw UNION window_write_effects x.inst_opcode)
          (DRESTRICT G (COMPL (set x.inst_outputs)))
          (tn with t_var := DRESTRICT tn.t_var (COMPL (set x.inst_outputs)))
          (w with <|vs_inst_idx := SUC w.vs_inst_idx;
                    vs_vars := DRESTRICT w.vs_vars (COMPL (set x.inst_outputs))|>)
      else Q G tn fn x w /\
        !w'. step_inst_base x w = OK w' ==>
          branch_window_cert Q fn PG n (tv DIFF set x.inst_outputs) tr tw
            (step_prov PG G x w') (step_taint x w w' tn)
            (w' with vs_inst_idx := SUC w.vs_inst_idx))
End

Definition branch_window_started_def:
  branch_window_started Q fn PG s G0 tn0 <=>
    !c. branch_window_inst fn s = SOME c /\ MEM c.inst_opcode [CREATE; CREATE2] ==>
      ?n. branch_window_cert Q fn PG n
        (set c.inst_outputs) (read_effects c.inst_opcode)
        (window_write_effects c.inst_opcode)
        (DRESTRICT G0 (COMPL (set c.inst_outputs)))
        (tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set c.inst_outputs)))
        (s with <|vs_inst_idx := SUC s.vs_inst_idx;
                  vs_vars := DRESTRICT s.vs_vars (COMPL (set c.inst_outputs))|>)
End

Triviality branch_window_reachable_cert:
  !cont fn PG s G0 tn0 tv tr tw G tn w.
    branch_create_window cont fn PG s G0 tn0 tv tr tw G tn w ==>
    branch_window_started Q fn PG s G0 tn0 ==>
    ?n. branch_window_cert Q fn PG n tv tr tw G tn w
Proof
  ho_match_mp_tac branch_create_window_ind >> rpt conj_tac
  >- simp[branch_window_started_def, branch_window_inst_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `branch_window_started _ _ _ _ _ _ ==> _`
    (mp_tac o UNDISCH) >>
  strip_tac >>
  Cases_on `n` >>
  qpat_x_assum `branch_window_cert _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once branch_window_cert_def, branch_window_inst_def] >>
  strip_tac >>
  qexists_tac `n'` >>
  fs[] >>
  metis_tac[window_successor_def]
QED

Theorem branch_window_cert_sound:
  branch_window_started Q fn PG s G0 tn0 ==>
  branch_create_window_ok Q cont fn PG G0 tn0 s
Proof
  rw[branch_create_window_ok_def] >>
  drule_all branch_window_reachable_cert >> strip_tac >>
  Cases_on `n` >> gvs[Once branch_window_cert_def, branch_window_inst_def]
QED

Theorem branch_window_cert_forgets:
  branch_window_started Q fn PG s G0 tn0 /\
  branch_create_window cont fn PG s G0 tn0 tv tr tw G tn w ==>
  DISJOINT tv (FDOM w.vs_vars)
Proof
  strip_tac >> drule_all branch_window_reachable_cert >> strip_tac >>
  Cases_on `n` >> gvs[Once branch_window_cert_def]
QED
