Theory createHaltDefs
Ancestors
  venomEffects venomExecSemantics

(* This walk steps past assertion aborts. Codegen also accounts for an
   assertion that stops the actual execution before CREATE. *)
Definition create_halt_run_def:
  create_halt_run M (fn:ir_function) bb j tv s <=>
    case get_instruction bb s.vs_inst_idx of
      NONE => F
    | SOME inst =>
      let tainted = (?x. MEM (Var x) inst.inst_operands /\ x IN tv) in
      if s.vs_inst_idx = j then
        MEM inst.inst_opcode [CREATE; CREATE2] /\ ~tainted /\ M fn inst s /\
        ?u. block_step bb s = (Abort ExHalt_abort u, T)
      else if MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE] then
        case block_step bb s of
          (Error _, _) => F
        | _ => create_halt_run M fn bb j tv (next_inst s)
      else if MEM inst.inst_opcode [CREATE; CREATE2] then
        ~tainted /\ M fn inst s /\
        case block_step bb s of
          (OK u, b) => if b then F else create_halt_run M fn bb j tv u
        | _ => F
      else
        Eff_MEMORY NOTIN write_effects inst.inst_opcode /\
        (write_effects inst.inst_opcode <> empty_effects ==> ~tainted) /\
        case block_step bb s of
          (OK u, b) =>
            if b then F
            else if Eff_MEMORY IN read_effects inst.inst_opcode /\ ~M fn inst s then
              (case inst.inst_outputs of
                 [out] => !w. create_halt_run M fn bb j (out INSERT tv) (update_var out w u)
               | _ => F)
            else create_halt_run M fn bb j
                   (if tainted then tv UNION set inst.inst_outputs else tv) u
        | _ => F
Termination
  WF_REL_TAC `measure (\(M,fn,bb,j,tv,s). LENGTH bb.bb_instructions - s.vs_inst_idx)` >>
  rw[venomInstTheory.get_instruction_def, venomStateTheory.next_inst_def] >>
  gvs[block_step_def, venomInstTheory.get_instruction_def, AllCaseEqs()] >>
  imp_res_tac step_inst_base_preserves_inst_idx >>
  gvs[venomStateTheory.next_inst_def, update_var_inst_idx]
End

Definition create_halt_exempt_def:
  create_halt_exempt M fn s <=>
    ~s.vs_call_ctx.cc_static /\
    ?bb j. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
           create_halt_run M fn bb j {} s
End
