Theory createWindowStraightTrial
Ancestors
  createWindowTrial venomInst rich_list venomState unitMemInv words
  ptrDiscipline unitTransformDefs contextCodegenRel

(* A certificate for the simulated cursors of one block. The assumed
   certificate starts just after the skipped CREATE. An OK step checks Q
   and passes the certificate to the next cursor. A skip updates the
   dependencies and ghosts without changing the machine state. *)
Definition straight_window_def:
  (straight_window Q fn PG [] tv tr tw G tn w <=> T) /\
  (straight_window Q fn PG (x::xs) tv tr tw G tn w <=>
    ~(?l. sole_successor x l) /\
    (if is_terminator x.inst_opcode \/ is_pseudo x.inst_opcode then T
     else if window_dependent tv tr tw x then
       (x.inst_outputs <> [] \/ read_effects x.inst_opcode <> empty_effects \/
        window_write_effects x.inst_opcode <> empty_effects ==>
        straight_window Q fn PG xs
          (tv UNION set x.inst_outputs)
          (tr UNION read_effects x.inst_opcode)
          (tw UNION window_write_effects x.inst_opcode)
          (DRESTRICT G (COMPL (set x.inst_outputs)))
          (tn with t_var := DRESTRICT tn.t_var (COMPL (set x.inst_outputs)))
          (w with vs_inst_idx := SUC w.vs_inst_idx))
     else Q G tn fn x w /\
       !w'. step_inst_base x w = OK w' ==>
         w'.vs_current_bb = w.vs_current_bb /\
         straight_window Q fn PG xs (tv DIFF set x.inst_outputs) tr tw
           (step_prov PG G x w') (step_taint x w w' tn)
           (w' with vs_inst_idx := SUC w.vs_inst_idx)))
End

Theorem straight_window_instruction:
  get_instruction bb k = SOME x ==>
  DROP k bb.bb_instructions = x :: DROP (SUC k) bb.bb_instructions
Proof
  simp[get_instruction_def] >> strip_tac >> gvs[] >>
  simp[GSYM DROP_BY_DROP_SUC]
QED

Definition straight_window_started_def:
  straight_window_started Q fn PG s G0 tn0 <=>
    !bb c. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
           get_instruction bb s.vs_inst_idx = SOME c /\
           MEM c.inst_opcode [CREATE; CREATE2] ==>
      straight_window Q fn PG (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
        (set c.inst_outputs) (read_effects c.inst_opcode)
        (window_write_effects c.inst_opcode)
        (DRESTRICT G0 (COMPL (set c.inst_outputs)))
        (tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set c.inst_outputs)))
        (s with vs_inst_idx := SUC s.vs_inst_idx)
End

Triviality straight_window_reachable:
  !cont fn PG s G0 tn0 tv tr tw G tn w.
    create_window cont fn PG s G0 tn0 tv tr tw G tn w ==>
    straight_window_started Q fn PG s G0 tn0 ==>
    !bb. lookup_block w.vs_current_bb fn.fn_blocks = SOME bb ==>
      straight_window Q fn PG (DROP w.vs_inst_idx bb.bb_instructions)
        tv tr tw G tn w
Proof
  ho_match_mp_tac create_window_ind >> rpt conj_tac
  >- simp[straight_window_started_def] >>
  rpt gen_tac >> strip_tac >> rpt strip_tac >> gvs[] >>
  res_tac >>
  drule straight_window_instruction >> strip_tac >>
  gvs[straight_window_def] >> metis_tac[]
QED

Theorem straight_window_at_cursor:
  straight_window_started Q fn PG s G0 tn0 ==>
  create_window_ok Q cont fn PG G0 tn0 s
Proof
  rw[create_window_ok_def] >>
  drule_all straight_window_reachable >> strip_tac >>
  drule straight_window_instruction >> strip_tac >>
  gvs[straight_window_def]
QED

Theorem straight_window_pure_row:
  s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
  inst.inst_opcode <> DALLOCA /\
  source_memory_read_ranges inst s = [] /\ source_memory_write_ranges inst s = [] /\
  EVERY (\op. op_taint tn op = {}) inst.inst_operands /\
  (!u v. MEM inst.inst_opcode [LT; GT; EQ] /\ inst.inst_operands = [Var u; Var v] ==>
         u NOTIN FDOM G /\ v NOTIN FDOM G) ==>
  raw_mem_ok ctx fn inst s /\ ptr_state_ok lo G tn fn inst s
Proof
  rw[raw_mem_ok_def, ptr_state_ok_def, inst_mem_ok_in_fn_def,
     inst_mem_below_frontiers_def, dalloca_no_wrap_def, access_ok_def, taint_ok_def] >>
  fs[listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem straight_window_independent_step:
  (~(?l. sole_successor x l) /\ ~is_terminator x.inst_opcode /\
   ~is_pseudo x.inst_opcode /\ ~window_dependent tv tr tw x) /\
  (Q G tn fn x w /\
   !w'. step_inst_base x w = OK w' ==>
     w'.vs_current_bb = w.vs_current_bb /\
     straight_window Q fn PG xs (tv DIFF set x.inst_outputs) tr tw
       (step_prov PG G x w') (step_taint x w w' tn)
       (w' with vs_inst_idx := SUC w.vs_inst_idx)) ==>
  straight_window Q fn PG (x::xs) tv tr tw G tn w
Proof
  simp[Once straight_window_def]
QED

Theorem straight_window_skip_step:
  (~(?l. sole_successor x l) /\ ~is_terminator x.inst_opcode /\
   ~is_pseudo x.inst_opcode /\ window_dependent tv tr tw x /\
   (x.inst_outputs <> [] \/ read_effects x.inst_opcode <> empty_effects \/
    window_write_effects x.inst_opcode <> empty_effects)) /\
  straight_window Q fn PG xs (tv UNION set x.inst_outputs)
    (tr UNION read_effects x.inst_opcode) (tw UNION window_write_effects x.inst_opcode)
    (DRESTRICT G (COMPL (set x.inst_outputs)))
    (tn with t_var := DRESTRICT tn.t_var (COMPL (set x.inst_outputs)))
    (w with vs_inst_idx := SUC w.vs_inst_idx) ==>
  straight_window Q fn PG (x::xs) tv tr tw G tn w
Proof
  simp[Once straight_window_def]
QED

Theorem straight_window_stop:
  ~(?l. sole_successor x l) /\ (is_terminator x.inst_opcode \/ is_pseudo x.inst_opcode) ==>
  straight_window Q fn PG (x::xs) tv tr tw G tn w
Proof
  simp[Once straight_window_def]
QED
