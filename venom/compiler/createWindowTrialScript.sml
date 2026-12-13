Theory createWindowTrial
Ancestors
  ptrDiscipline venomEffects venomInst venomState venomExecSemantics
  finite_map list pred_set

(* Vyper's write effects: a creation writes all but memory and
   immutables. *)
Definition window_write_effects_def:
  window_write_effects op =
    if MEM op [CREATE; CREATE2] then all_effects DIFF {Eff_MEMORY; Eff_IMMUTABLES}
    else write_effects op
End

(* x must stay behind the skipped instructions: it reads a variable they
   define, or its effects conflict with theirs.  tv, tr and tw are their
   outputs, read effects and write effects. *)
Definition window_dependent_def:
  window_dependent tv tr tw x <=>
    ~DISJOINT tv (set (inst_uses x)) \/
    ~DISJOINT tw (read_effects x.inst_opcode UNION window_write_effects x.inst_opcode) \/
    ~DISJOINT tr (window_write_effects x.inst_opcode)
End

(* A terminator whose only successor is l. *)
Definition sole_successor_def:
  sole_successor x l <=>
    x.inst_opcode = JMP /\ x.inst_operands = [Label l] \/
    x.inst_opcode = JNZ /\ ?c. x.inst_operands = [c; Label l; Label l]
End

(* A PHI whose operand for the predecessor prev is a skipped output. *)
Definition window_phi_dependent_def:
  window_phi_dependent tv prev inst <=>
    ?v. resolve_phi prev inst.inst_operands = SOME (Var v) /\ v IN tv
End

(* The outputs of a block's PHI prefix, and of its dependent PHIs. *)
Definition phi_outputs_def:
  phi_outputs insts =
    set (FLAT (MAP (\i. i.inst_outputs) (TAKE (phi_prefix_length insts) insts)))
End

Definition window_phi_skipped_def:
  window_phi_skipped tv prev insts =
    set (FLAT (MAP (\i. i.inst_outputs)
      (FILTER (window_phi_dependent tv prev) (TAKE (phi_prefix_length insts) insts))))
End

(* eval_phis with the dependent PHIs left out: the rest read the entry
   state in parallel. *)
Definition window_eval_phis_def:
  window_eval_phis tv prev s [] = OK s /\
  window_eval_phis tv prev s (inst::rest) =
    if inst.inst_opcode <> PHI then OK s
    else if window_phi_dependent tv prev inst then window_eval_phis tv prev s rest
    else
      case eval_one_phi s inst of
        NONE => Error "phi evaluation failed"
      | SOME (out, v) =>
          case window_eval_phis tv prev s rest of
            OK s' => OK (update_var out v s')
          | err => err
End

(* The run DFT may schedule above the CREATE or CREATE2 at s, with the
   pointer ghosts, started from G0 and tn0, each step taken only from a
   state where cont holds.  The create is skipped and its output never
   read.  An instruction dependent on a skipped one is skipped too,
   unless it has no output and no effect (an ASSERT): DFT keeps
   everything after such an instruction behind it, so the window ends
   there.  Any other instruction is stepped; a step that redefines a
   skipped output frees that name.  The window follows edges allowed by
   advance and skips PHIs that select a skipped output.  The forget parameter
   specifies how the trial treats the variable bindings of skipped outputs. *)
Inductive create_window_with_forget:
[~start:]
  (!advance cont fn PG s G0 tn0 bb c.
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb s.vs_inst_idx = SOME c /\
     MEM c.inst_opcode [CREATE; CREATE2] ==>
     create_window_with_forget forget advance cont fn PG s G0 tn0
       (set c.inst_outputs) (read_effects c.inst_opcode)
       (window_write_effects c.inst_opcode)
       (DRESTRICT G0 (COMPL (set c.inst_outputs)))
       (tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set c.inst_outputs)))
       (forget (set c.inst_outputs) (s with vs_inst_idx := SUC s.vs_inst_idx)))
[~skip:]
  (!advance cont fn PG s G0 tn0 tv tr tw G tn w bb x.
     create_window_with_forget forget advance cont fn PG s G0 tn0 tv tr tw G tn w /\ cont G tn fn w /\
     lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb w.vs_inst_idx = SOME x /\
     ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
     window_dependent tv tr tw x /\
     (x.inst_outputs <> [] \/ read_effects x.inst_opcode <> empty_effects \/
      window_write_effects x.inst_opcode <> empty_effects) ==>
     create_window_with_forget forget advance cont fn PG s G0 tn0
       (tv UNION set x.inst_outputs)
       (tr UNION read_effects x.inst_opcode)
       (tw UNION window_write_effects x.inst_opcode)
       (DRESTRICT G (COMPL (set x.inst_outputs)))
       (tn with t_var := DRESTRICT tn.t_var (COMPL (set x.inst_outputs)))
       (forget (set x.inst_outputs) (w with vs_inst_idx := SUC w.vs_inst_idx)))
[~step:]
  (!advance cont fn PG s G0 tn0 tv tr tw G tn w bb x w'.
     create_window_with_forget forget advance cont fn PG s G0 tn0 tv tr tw G tn w /\ cont G tn fn w /\
     lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb w.vs_inst_idx = SOME x /\
     ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
     ~window_dependent tv tr tw x /\
     step_inst_base x w = OK w' ==>
     create_window_with_forget forget advance cont fn PG s G0 tn0 (tv DIFF set x.inst_outputs) tr tw
       (step_prov PG G x w') (step_taint x w w' tn)
       (w' with vs_inst_idx := SUC w.vs_inst_idx))
[~succ:]
  (!advance cont fn PG s G0 tn0 tv tr tw G tn w bb x l bb' w1 skipped tn'.
     create_window_with_forget forget advance cont fn PG s G0 tn0 tv tr tw G tn w /\ cont G tn fn w /\
     lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb w.vs_inst_idx = SOME x /\
     advance tv x w l /\ lookup_block l fn.fn_blocks = SOME bb' /\
     window_eval_phis tv w.vs_current_bb (jump_to l w) bb'.bb_instructions = OK w1 /\
     skipped = window_phi_skipped tv w.vs_current_bb bb'.bb_instructions /\
     tn' = entry_taint_vars fn (jump_to l w) tn ==>
     create_window_with_forget forget advance cont fn PG s G0 tn0
       ((tv DIFF phi_outputs bb'.bb_instructions) UNION skipped) tr tw
       (DRESTRICT (entry_prov fn (jump_to l w) G) (COMPL skipped))
       (tn' with t_var := DRESTRICT tn'.t_var (COMPL skipped))
       (forget skipped (w1 with vs_inst_idx := phi_prefix_length bb'.bb_instructions)))
End

Definition create_window_with_def:
  create_window_with = create_window_with_forget (\(tv:string set) (w:venom_state). w)
End

val keep_window_vars =
  REWRITE_RULE [GSYM create_window_with_def] o BETA_RULE o
    ISPEC ``\(tv:string set) (w:venom_state). w``;

Theorem create_window_with_start = keep_window_vars create_window_with_forget_start
Theorem create_window_with_skip = keep_window_vars create_window_with_forget_skip
Theorem create_window_with_step = keep_window_vars create_window_with_forget_step
Theorem create_window_with_succ = keep_window_vars create_window_with_forget_succ
Theorem create_window_with_rules =
  LIST_CONJ (map keep_window_vars (CONJUNCTS create_window_with_forget_rules))
Theorem create_window_with_ind = keep_window_vars create_window_with_forget_ind

Definition create_window_def:
  create_window = create_window_with (\tv x w l. sole_successor x l)
End

val use_draft_successor =
  REWRITE_RULE [GSYM create_window_def] o BETA_RULE o
    ISPEC ``\(tv:string set) x (w:venom_state) l. sole_successor x l``;

Theorem create_window_rules =
  LIST_CONJ (map use_draft_successor (CONJUNCTS create_window_with_rules))

(* GAS in the window can use any oracle readings. *)
Definition create_window_ok_def:
  create_window_ok Q cont fn PG G0 tn0 s <=>
    !rs tv tr tw G tn w bb x.
      create_window cont fn PG (s with vs_gas_readings := rs) G0 tn0
        tv tr tw G tn w /\
      lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb w.vs_inst_idx = SOME x /\
      ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
      ~window_dependent tv tr tw x ==>
      Q G tn fn x w
End

(* Every reachable create inside the cut has its window, stopped as
   ptr_discipline is at decode_stop: what it steps meets the memory fact
   M and the pointer facts at lo, with the create's own ghosts. *)
Definition create_windows_ok_def:
  create_windows_ok cut M lo ctx vs <=>
    !stk PG G tn fn inst s.
      frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
        vs ctx stk PG G tn fn inst s /\
      cut s /\ MEM inst.inst_opcode [CREATE; CREATE2] ==>
      create_window_ok
        (\G tn fn x w. M ctx fn x w /\
           (ptr_state_ok lo G tn fn x w \/ decode_stop G tn fn w))
        (\G tn fn w. ~decode_stop G tn fn w)
        fn PG G tn s
End
