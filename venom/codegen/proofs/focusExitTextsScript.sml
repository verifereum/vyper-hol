Theory focusExitTexts
Ancestors
  jointRequestCut jointTraceMemory gasFocusUniformStop

(* Statement texts for the focus exit taking its memory facts from the
   replay's own rows when the run ends natively.  Nothing here is a
   theorem: each text is checked to be a closed proposition and printed. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);

(* T1.  A joint trace whose last configuration ends the run holds every
   raw-reachable state of its context.  Ending the run is said of the
   components two traces agree on (cut_joint_trace_execution_agrees): the
   call stack's projection, the function, the instruction and the state. *)
val maximal_text = close_tm ``
  EVERY wf_function C.ctx_functions /\
  joint_trace vs0 C q0 es qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
  inst.inst_opcode <> INVOKE /\
  (!fuel u. step_inst fuel C inst s = OK u ==> is_terminator inst.inst_opcode /\ u.vs_halted) /\
  (!fuel ir u. step_inst fuel C inst s = IntRet ir u ==> stk = []) /\
  raw_reachable vs0 C g j t ==>
  ?n stk' PG' G' tn' oms' om' hs' h'.
    n <= LENGTH es /\
    EL n (q0::qs) = JointConfig stk' PG' G' tn' g j t oms' om' hs' h'``;
val () = print_text "T1: maximal joint trace" maximal_text;

(* T1's new fact: no joint transition leaves a configuration that ends the
   run, whatever its ghost components. *)
val no_transition_text = close_tm ``
  inst.inst_opcode <> INVOKE /\
  (!fuel u. step_inst fuel C inst s = OK u ==> is_terminator inst.inst_opcode /\ u.vs_halted) /\
  (!fuel ir u. step_inst fuel C inst s = IntRet ir u ==> stk = []) ==>
  ~joint_transition C (JointConfig stk PG G tn fn inst s oms om hs h) ev r``;
val () = print_text "T1a: no transition past a run end" no_transition_text;

(* T3.  focus_joint_selectable_stop_or_guards_at (gasFocusUniformStop,
   local) with the memory test widened to RETURN and REVERT: the failure
   disjunct admits them, and the native-end disjunct carries stage 9's own
   step and the guard under the widened antecedent.  The row disjunct is
   unchanged. *)
val classify_text = close_tm ``
  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  joint_trace vs0 C9 q90 evs9 qs9
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  C8.ctx_entry = SOME entry /\ o1_ctx_shape C9 /\ code_layout_valid vs0 /\
  ((?post. step_inst 0 C9 inst9 s9 = OK post) \/
   (inst9.inst_opcode <> PHI /\ ~is_param_opcode inst9.inst_opcode)) ==>
  ((~in_revert_forward fn9 s9 /\
    (inst9.inst_opcode <> INVOKE /\ ~is_terminator inst9.inst_opcode ==>
      source_memory_reads_disjoint cpl inst9 s9 /\
      context_source_memory_writes_disjoint cpl inst9 s9) /\
    ((guarded \/ fin = asm_opt_finalizer) ==>
      !dst x sz src off.
        inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
        code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
        FLOOKUP asm_lo "code_end" = SOME off ==>
        w2n (src - n2w off) < dimword (:256) DIV 2) /\
    active_inst fn9 inst9 s9 /\
    (inst9.inst_opcode = INVOKE ==>
      ?nm ops callee args ent.
        decode_invoke inst9 = SOME (nm,ops) /\
        lookup_function nm C9.ctx_functions = SOME callee /\
        eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent) /\
    (inst9.inst_opcode <> INVOKE ==>
      (?u. step_inst 0 C9 inst9 s9 = OK u /\ ~u.vs_halted) \/
      (stk9 <> [] /\ ?ir u. step_inst 0 C9 inst9 s9 = IntRet ir u))) \/
   ((inv_memory_observation inst8.inst_opcode \/ is_fallible inst8 \/
     inst8.inst_opcode = INVOKE \/ is_terminator inst8.inst_opcode) /\
    ((inst9 = inst8 /\ inst8.inst_opcode <> INVOKE /\
       ((?u. step_inst fuel C8 inst8 s8 = Halt u) \/
        (?ex u. step_inst fuel C8 inst8 s8 = Abort ex u)) /\
       ((?u. step_inst 0 C9 inst9 s9 = Halt u) \/
        (?ex u. step_inst 0 C9 inst9 s9 = Abort ex u)) /\
       ~in_revert_forward fn9 s9 /\
       (inst9.inst_opcode <> INVOKE /\
        (~is_terminator inst9.inst_opcode \/ MEM inst9.inst_opcode [RETURN; REVERT]) ==>
         source_memory_reads_disjoint cpl inst9 s9 /\
         context_source_memory_writes_disjoint cpl inst9 s9) /\
       ((guarded \/ fin = asm_opt_finalizer) ==>
         !dst x sz src off.
           inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
           code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
           FLOOKUP asm_lo "code_end" = SOME off ==>
           w2n (src - n2w off) < dimword (:256) DIV 2) /\
       active_inst fn9 inst9 s9) \/
     in_revert_forward fn9 s9 \/
     (inst9.inst_opcode <> INVOKE /\
        (~is_terminator inst9.inst_opcode \/ MEM inst9.inst_opcode [RETURN; REVERT]) /\
      (~source_memory_reads_disjoint cpl inst9 s9 \/
       ~context_source_memory_writes_disjoint cpl inst9 s9)) \/
     ((guarded \/ fin = asm_opt_finalizer) /\
      ?dst x sz src off.
        inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
        code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
        FLOOKUP asm_lo "code_end" = SOME off /\
        ~(w2n (src - n2w off) < dimword (:256) DIV 2)) \/
     (inst9.inst_opcode = INVOKE /\
      ~(?nm ops callee args ent.
        decode_invoke inst9 = SOME (nm,ops) /\
        lookup_function nm C9.ctx_functions = SOME callee /\
        eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent)) \/
     (inst9.inst_opcode <> INVOKE /\ ?err. step_inst 0 C9 inst9 s9 = Error err))))``;
val () = print_text "T3: stop classification, widened memory test" classify_text;

(* T4.  The generic exit: a joint trace whose rows below the stop are the
   replay's and whose stop is a native end with the widened guard gives the
   lowered invariant and, where the CODECOPY row holds, the code_end bound
   over every raw-reachable state. *)
val exit_text = close_tm ``
  o1_ctx_shape C /\ generate_context_plan C = SOME cpl /\
  max_live_eom C = SOME eom /\ vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
  (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP asm_lo l)) /\
  joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
  (!k. k < LENGTH evs ==>
    case EL k (q0::qs) of JointConfig stk' PG' G' tn' fn' inst' s' oms' om' hs' h' =>
      ~in_revert_forward fn' s' /\
      (inst'.inst_opcode <> INVOKE /\ ~is_terminator inst'.inst_opcode ==>
        source_memory_reads_disjoint cpl inst' s' /\
        context_source_memory_writes_disjoint cpl inst' s') /\
      ((guarded \/ fin = asm_opt_finalizer) ==>
        !dst x sz src off.
          inst'.inst_opcode = CODECOPY /\ inst'.inst_operands = [dst; Var x; sz] /\
          code_end_var fn' x /\ eval_operand (Var x) s' = SOME src /\
          FLOOKUP asm_lo "code_end" = SOME off ==>
          w2n (src - n2w off) < dimword (:256) DIV 2) /\
      active_inst fn' inst' s' /\
      (inst'.inst_opcode = INVOKE ==>
        ?nm ops callee args ent.
          decode_invoke inst' = SOME (nm,ops) /\
          lookup_function nm C.ctx_functions = SOME callee /\
          eval_operands ops s' = SOME args /\ setup_callee callee args s' = SOME ent) /\
      (inst'.inst_opcode <> INVOKE ==>
        (?u. step_inst 0 C inst' s' = OK u /\ ~u.vs_halted) \/
        (stk' <> [] /\ ?ir u. step_inst 0 C inst' s' = IntRet ir u))) /\
  inst.inst_opcode <> INVOKE /\
  ((?u. step_inst 0 C inst s = Halt u) \/ (?ex u. step_inst 0 C inst s = Abort ex u)) /\
  ~in_revert_forward fn s /\
  ((~is_terminator inst.inst_opcode \/ MEM inst.inst_opcode [RETURN; REVERT]) ==>
    source_memory_reads_disjoint cpl inst s /\
    context_source_memory_writes_disjoint cpl inst s) /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
    !dst x sz src off.
      inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; Var x; sz] /\
      code_end_var fn x /\ eval_operand (Var x) s = SOME src /\
      FLOOKUP asm_lo "code_end" = SOME off ==>
      w2n (src - n2w off) < dimword (:256) DIV 2) ==>
  o1_lowered_inv C vs0 /\
  ((guarded \/ fin = asm_opt_finalizer) ==> code_end_offset_ok (raw_reachable vs0) C)``;
val () = print_text "T4: generic focus exit" exit_text;
