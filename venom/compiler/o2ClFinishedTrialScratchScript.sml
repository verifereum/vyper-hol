(* Scratch, statements only: the finished callee's no-write line, with every
   missing line a named hypothesis.  g is the finished callee, t its entry
   state, Xf the finished context, PG the chosen entry record list, ro the
   finished context's marks.  A run of g starts with an empty stack, so a
   point with stk = [] is in g's own frame and any other point is in a frame
   g called.  The one Theorem is admitted. *)
Theory o2ClFinishedTrialScratch
Ancestors
  readonlyProvenanceSupport readonlyMemoryArgsDefs invokeCopyFwdCommonDefs
  ptrDiscipline codegenRel o1PassLift
  venomExecSemantics venomWf venomInst venomState finite_map list
  o2FmpLoweringHandoffDefs o2DynRootsDefs o2MiddleStretchDefs
  o2PassContract o1PassContract fmpStageRel gasEventPadding gasCount
  gasEvents passSimulationDefs option ptrStaticDiscipline
  unitMemInv unitShapeDefs stackPlanGen
  o2ConcretizeCutScratch o1SafeUpto
  concretizePtrChronologicalHistory concretizePtrStagePlacements
  concretizePtrPairedFields concretizePtrPairedPrefix
  contextCodegenRel decodeAbortDefs decodeStopReach lowerDloadPtrForward

(* ===== The reach relation from a general start ===== *)

(* Copied by script from the start-reach scratch theory (local commit
   6acda2e2a3); its stepping rules are the landed frame_reachable's. *)
Inductive frame_reachable_from:
[~entry:]
  (!fn0 stk0 PG0 G0 tn0 vs0 ctx lbl inst s1.
     fn_entry_label fn0 = SOME lbl /\
     enters_block fn0
       (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s1 /\
     active_inst fn0 inst s1 ==>
     frame_reachable_from retaint fn0 stk0 PG0 G0 tn0 vs0 ctx stk0 PG0 G0 tn0 fn0 inst s1)
[~next:]
  (!fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn fn inst inst' s s' fuel.
     frame_reachable_from retaint fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
     ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = OK s' /\
     active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
     frame_reachable_from retaint fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG (step_prov PG G inst s')
       (mode_step_taint retaint inst s s' tn) fn inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx))
[~block:]
  (!fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn fn inst inst' s s' s1 fuel.
     frame_reachable_from retaint fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
     is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
     frame_reachable_from retaint fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG (entry_prov fn s' G)
       (entry_taint_vars fn s' tn) fn inst' s1)
[~call:]
  (!fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn caller inv s nm ops callee args cs s1 inst.
     frame_reachable_from retaint fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn caller inv s /\
     active_inst caller inv s /\
     inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm ctx.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee inst s1 ==>
     frame_reachable_from retaint fn0 stk0 PG0 G0 tn0 vs0 ctx
       (<| cf_fn := caller; cf_inst := inv; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY (callee_entry_taint retaint G tn callee inv) callee inst s1)
[~ret:]
  (!fn0 stk0 PG0 G0 tn0 vs0 ctx f stk PG G tn fn rinst s ret s_end s' inst' fuel.
     frame_reachable_from retaint fn0 stk0 PG0 G0 tn0 vs0 ctx (f::stk) PG G tn fn rinst s /\
     active_inst fn rinst s /\
     step_inst fuel ctx rinst s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
       SOME s' /\
     active_inst f.cf_fn inst'
       (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     frame_reachable_from retaint fn0 stk0 PG0 G0 tn0 vs0 ctx stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx))
End

(* ===== Words the lines share ===== *)

Definition cl_point_def:
  cl_point Xf g PG t stk PG1 G fn inst s <=>
    ?tn. frame_reachable_from F g [] PG FEMPTY entry_taint t Xf
           stk PG1 G tn fn inst s
End

Definition cl_in_range_def:
  cl_in_range (r : num # num) i <=> FST r <= i /\ i < FST r + SND r
End

(* A record of the chosen list all of whose positions are marked. *)
Definition cl_protected_def:
  cl_protected ro g PG r <=>
    MEM (SOME r) PG /\
    !k. k < LENGTH PG /\ EL k PG = SOME r ==> ro g.fn_name k
End

(* inst, at s, writes byte i through the address operand op. *)
Definition cl_writes_def:
  cl_writes inst s op i <=>
    ?wo off len.
      mem_write_ops inst = SOME wo /\ wo.iao_ofst = op /\
      eval_operand op s = SOME off /\
      MEM (w2n off,len) (source_memory_write_ranges inst s) /\
      w2n off <= i /\ i < w2n off + len
End

(* Overlap and apartness at the points whose stack satisfies P. *)
Definition cl_overlap_at_def:
  cl_overlap_at P Xf g ro PG t <=>
    !stk PG1 G fn inst s r q op i.
      cl_point Xf g PG t stk PG1 G fn inst s /\ P stk /\
      cl_protected ro g PG r /\ op_prov G op = SOME q /\
      cl_writes inst s op i /\ cl_in_range r i ==>
      q = r
End

Definition cl_apart_at_def:
  cl_apart_at P Xf g ro PG t <=>
    !stk PG1 G fn inst s r op i.
      cl_point Xf g PG t stk PG1 G fn inst s /\ P stk /\
      cl_protected ro g PG r /\ op_prov G op = NONE /\
      cl_writes inst s op i ==>
      ~cl_in_range r i
End

(* ===== The named hypotheses, in the order's order ===== *)

(* 1, first fact *)
Definition cl_callee_ssa_def:
  cl_callee_ssa g <=> wf_ssa g
End

(* 1, second fact *)
Definition cl_callee_param_order_def:
  cl_callee_param_order g <=> ricf_param_order_ok g
End

(* 2: one entry per user parameter; an argument whose record overlaps a
   protected one carries that same record, so it is marked too. *)
Definition cl_entry_list_def:
  cl_entry_list ro g PG <=>
    LENGTH PG = LENGTH (fn_user_param_insts g) /\
    !r r' i.
      cl_protected ro g PG r /\ MEM (SOME r') PG /\
      cl_in_range r i /\ cl_in_range r' i ==>
      r' = r
End

(* 3 *)
Definition cl_overlap_own_def:
  cl_overlap_own Xf g ro PG t m jr te <=>
    (run_blocks m Xf g t = IntRet jr te ==>
     cl_overlap_at (\stk. stk = []) Xf g ro PG t)
End

(* 4 *)
Definition cl_apart_own_def:
  cl_apart_own Xf g ro PG t m jr te <=>
    (run_blocks m Xf g t = IntRet jr te ==>
     cl_apart_at (\stk. stk = []) Xf g ro PG t)
End

(* 5, not a hypothesis of the header: readonly_site_support_step gives it. *)
Definition cl_bump_step_def:
  cl_bump_step Xf ro <=>
    !V fn G PG inst s' q.
      readonly_origin_contract Xf.ctx_functions ro V fn /\
      readonly_site_support V fn G q /\ readonly_param_support ro fn PG q /\
      MEM inst (fn_insts fn) /\ inst.inst_opcode = BUMP ==>
      readonly_site_support V fn (step_prov PG G inst s') q
End

(* 6, overlap *)
Definition cl_overlap_called_def:
  cl_overlap_called Xf g ro PG t m jr te <=>
    (run_blocks m Xf g t = IntRet jr te ==>
     cl_overlap_at (\stk. stk <> []) Xf g ro PG t)
End

(* 6, apartness *)
Definition cl_apart_called_def:
  cl_apart_called Xf g ro PG t m jr te <=>
    (run_blocks m Xf g t = IntRet jr te ==>
     cl_apart_at (\stk. stk <> []) Xf g ro PG t)
End

(* 7, not a hypothesis of the header: a line of the caller's side of the call.
   dsites maps the caller's dynamic allocations, by generation, to their
   sites. *)
Definition cl_dyn_subrange_def:
  cl_dyn_subrange (dsites : (num # num) |-> (num # num)) ro g PG <=>
    !r key site i.
      cl_protected ro g PG r /\ FLOOKUP dsites key = SOME site /\
      cl_in_range r i /\ cl_in_range site i ==>
      FST site <= FST r /\ FST r + SND r <= FST site + SND site
End

(* 8 *)
Definition cl_no_carry_to_bytes_def:
  cl_no_carry_to_bytes Xf g ro PG t m jr te <=>
    !r. fn_entry_state g t /\ run_blocks m Xf g t = IntRet jr te /\
        cl_protected ro g PG r /\
        cl_overlap_own Xf g ro PG t m jr te /\
        cl_apart_own Xf g ro PG t m jr te /\
        cl_overlap_called Xf g ro PG t m jr te /\
        cl_apart_called Xf g ro PG t m jr te /\
        (!stk PG1 G fn inst s wo.
           cl_point Xf g PG t stk PG1 G fn inst s /\
           mem_write_ops inst = SOME wo ==>
           op_prov G wo.iao_ofst <> SOME r) ==>
        !i. cl_in_range r i ==>
            read_byte i te.vs_memory = read_byte i t.vs_memory
End

(* 9: at every call of the returning run, the operand at the hidden
   free-pointer position carries no protected record. *)
Definition cl_hidden_pos_apart_def:
  cl_hidden_pos_apart Xf g ro PG t m jr te <=>
    (run_blocks m Xf g t = IntRet jr te ==>
     !stk PG1 G fn inst s r nm ops k.
       cl_point Xf g PG t stk PG1 G fn inst s /\ cl_protected ro g PG r /\
       inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) /\
       k < LENGTH ops /\
       icf_invoke_layout Xf.ctx_functions inst = SOME (nm, SOME (SUC k)) ==>
       op_prov G (EL k ops) <> SOME r)
End

(* Six lines on the finished context. *)
Definition cl_no_dalloca_def:
  cl_no_dalloca Xf <=> ~ctx_has_dalloca Xf
End

Definition cl_no_alloca_def:
  cl_no_alloca Xf <=>
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn))
      Xf.ctx_functions
End

Definition cl_ssa_all_def:
  cl_ssa_all Xf <=> EVERY wf_ssa Xf.ctx_functions
End

Definition cl_param_order_all_def:
  cl_param_order_all Xf <=> EVERY ricf_param_order_ok Xf.ctx_functions
End

Definition cl_inst_wf_all_def:
  cl_inst_wf_all Xf <=> EVERY fn_inst_wf Xf.ctx_functions
End

Definition cl_distinct_names_def:
  cl_distinct_names Xf <=>
    ALL_DISTINCT (MAP (\fn. fn.fn_name) Xf.ctx_functions)
End

(* ricf_analysis_readonly_origin_contract_fn with its marks and origins as
   the variables ro and V. *)
Definition cl_marks_contract_def:
  cl_marks_contract Xf ro V <=>
    !fn. ALL_DISTINCT (MAP (\f. f.fn_name) Xf.ctx_functions) /\
         MEM fn Xf.ctx_functions /\ wf_ssa fn /\ ricf_param_order_ok fn /\
         fn_inst_wf fn ==>
         readonly_origin_contract Xf.ctx_functions ro V fn
End

(* ===== The header ===== *)

Theorem cl_finished_callee_no_write:
  !Xf nm g ro V PG t m jr te.
    lookup_function nm Xf.ctx_functions = SOME g /\ fn_entry_state g t /\
    run_blocks m Xf g t = IntRet jr te /\
    cl_callee_ssa g /\ cl_callee_param_order g /\
    cl_entry_list ro g PG /\
    cl_overlap_own Xf g ro PG t m jr te /\
    cl_apart_own Xf g ro PG t m jr te /\
    cl_overlap_called Xf g ro PG t m jr te /\
    cl_apart_called Xf g ro PG t m jr te /\
    cl_no_carry_to_bytes Xf g ro PG t m jr te /\
    cl_hidden_pos_apart Xf g ro PG t m jr te /\
    cl_no_dalloca Xf /\ cl_no_alloca Xf /\
    cl_ssa_all Xf /\ cl_param_order_all Xf /\ cl_inst_wf_all Xf /\
    cl_distinct_names Xf /\ cl_marks_contract Xf ro V ==>
    !r i. cl_protected ro g PG r /\ cl_in_range r i ==>
          read_byte i te.vs_memory = read_byte i t.vs_memory
Proof
  cheat
QED

(* ===== Second header: the crossing to the output form of position 37 =====

   form 37 g is the function as the hand-off takes it, form 38 g as the
   hand-off leaves it; X = all_at C form 37 and X' = stretch_ctx C form 38 g
   are the hand-off's own two contexts.  s and t are the paired entry states.
   PG is the record list the hand-off's entry relation names, PG0 the chosen
   list of form 37 g, PG' the chosen list of form 38 g.  psites maps an
   allocation id to the placed static site of the function. *)

(* Copied by script from the start-reach scratch theory (local commit
   6acda2e2a3). *)
Inductive frame_reachable_while_from:
[~entry:]
  (!Q fn0 stk0 PG0 G0 tn0 vs0 ctx lbl inst s1.
     fn_entry_label fn0 = SOME lbl /\
     enters_block fn0
       (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s1 /\
     active_inst fn0 inst s1 ==>
     frame_reachable_while_from retaint Q fn0 stk0 PG0 G0 tn0 vs0 ctx stk0 PG0 G0 tn0 fn0 inst s1)
[~next:]
  (!Q fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn fn inst inst' s s' fuel.
     frame_reachable_while_from retaint Q fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn fn inst s /\
     active_inst fn inst s /\ Q G tn fn inst s /\
     ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = OK s' /\
     active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
     frame_reachable_while_from retaint Q fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG (step_prov PG G inst s')
       (mode_step_taint retaint inst s s' tn) fn inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx))
[~block:]
  (!Q fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn fn inst inst' s s' s1 fuel.
     frame_reachable_while_from retaint Q fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn fn inst s /\
     active_inst fn inst s /\ Q G tn fn inst s /\
     is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
     frame_reachable_while_from retaint Q fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG (entry_prov fn s' G)
       (entry_taint_vars fn s' tn) fn inst' s1)
[~call:]
  (!Q fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn caller inv s nm ops callee args cs s1 inst.
     frame_reachable_while_from retaint Q fn0 stk0 PG0 G0 tn0 vs0 ctx stk PG G tn caller inv s /\
     active_inst caller inv s /\ Q G tn caller inv s /\
     inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm ctx.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee inst s1 ==>
     frame_reachable_while_from retaint Q fn0 stk0 PG0 G0 tn0 vs0 ctx
       (<| cf_fn := caller; cf_inst := inv; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY (callee_entry_taint retaint G tn callee inv) callee inst s1)
[~ret:]
  (!Q fn0 stk0 PG0 G0 tn0 vs0 ctx f stk PG G tn fn rinst s ret s_end s' inst' fuel.
     frame_reachable_while_from retaint Q fn0 stk0 PG0 G0 tn0 vs0 ctx (f::stk) PG G tn fn rinst s /\
     active_inst fn rinst s /\ Q G tn fn rinst s /\
     step_inst fuel ctx rinst s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
       SOME s' /\
     active_inst f.cf_fn inst'
       (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     frame_reachable_while_from retaint Q fn0 stk0 PG0 G0 tn0 vs0 ctx stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx))
End

(* (a) in the function's own frame, on a returning run, a write through an
   operand with a record lies inside that record, and a record that starts
   below the end of the fixed region is on the chosen list. *)
Definition cr_src_recorded_write_def:
  cr_src_recorded_write C form g PG0 eom s <=>
    !m0 ir se.
      run_blocks m0 (all_at C form 37) (form 37 g) s = IntRet ir se ==>
      !PG1 G fn inst u op b sz i.
        cl_point (all_at C form 37) (form 37 g) PG0 s [] PG1 G fn inst u /\
        op_prov G op = SOME (b,sz) /\ cl_writes inst u op i ==>
        cl_in_range (b,sz) i /\ (b < eom ==> MEM (SOME (b,sz)) PG0)
End

(* (b) the five antecedents of fmp_handoff_dyn_sep_def *)
Definition cr_handoff_step_def:
  cr_handoff_step rpolicy C form g <=>
    MEM g (ctx_fn_names C) /\
    lookup_function (form 37 g).fn_name (all_at C form 37).ctx_functions =
      SOME (form 37 g) /\
    lookup_function (form 37 g).fn_name
      (stretch_ctx C form 38 g).ctx_functions = SOME (form 38 g) /\
    ?observed sp out.
      fn_pass_step rpolicy (CFP_Simple VP_FmpLowering)
        observed sp (form 37 g) out /\
      out.fpo_function = form 38 g /\
      fmp_lowering_view (stretch_ctx C form 38 g) (form 37 g) observed
End

Definition cr_handoff_callees_def:
  cr_handoff_callees Del C form g vs' fmp eom <=>
    fmp_stretch_callees Del (all_at C form 37) (stretch_ctx C form 38 g)
      vs' fmp eom (form 37 g)
End

Definition cr_handoff_root_def:
  cr_handoff_root D C form g vs' fmp eom gs0 <=>
    fmp_stretch_root D (all_at C form 37) (stretch_ctx C form 38 g)
      vs' fmp eom gs0
End

Definition cr_handoff_entry_def:
  cr_handoff_entry D C form g vs' fmp eom gs0 sm lo stk PG G tn p fl ei s t <=>
    fmp_stretch_entry D (all_at C form 37) (fmp_src_root vs' fmp gs0)
      vs' fmp eom sm lo stk PG G tn p fl (form 37 g) (form 38 g) ei s t
End

Definition cr_handoff_gas_def:
  cr_handoff_gas Del C form g s t <=>
    !fuel. gas_event_pad (\e. FST e <> (form 37 g).fn_name /\ Del e)
             (gas_events_blocks fuel (all_at C form 37) (form 37 g) s)
             s.vs_gas_readings t.vs_gas_readings
End

(* (c) a BUMP's first output has a record of the second form *)
Definition cr_bump_record_def:
  cr_bump_record g' <=>
    !inst s R ptr rest site.
      MEM inst (fn_insts g') /\ inst.inst_opcode = BUMP /\
      inst.inst_outputs = ptr::rest /\ ~MEM ptr rest /\
      dyn_alloc_site inst s = SOME site ==>
      ?k. FLOOKUP (gen_step inst s R).re_vars ptr = SOME k /\
          FLOOKUP (gen_step inst s R).re_sites k = SOME site
End

(* (c) an access through it stays inside that allocation *)
Definition cr_bump_inside_def:
  cr_bump_inside X' g' t <=> dyn_sep_guard X' g' t
End

(* (d) *)
Definition cr_static_apart_def:
  cr_static_apart (psites : num |-> (num # num)) ro g' PG' <=>
    !aid site r i.
      FLOOKUP psites aid = SOME site /\ cl_protected ro g' PG' r /\
      cl_in_range site i ==>
      ~cl_in_range r i
End

(* (e) the chosen list of form 37 g extends the entry relation's list *)
Definition cr_entry_ext_def:
  cr_entry_ext PG (PG0 : (num # num) option list) <=>
    !k r. k < LENGTH PG /\ EL k PG = SOME r ==>
          k < LENGTH PG0 /\ EL k PG0 = SOME r
End

(* (e) the chosen list of form 38 g is its image under the site map *)
Definition cr_entry_tie_def:
  cr_entry_tie sm PG0 PG' <=>
    LENGTH PG' = LENGTH PG0 /\
    !k. k < LENGTH PG0 ==>
        EL k PG' =
        OPTION_MAP
          (\r. case FLOOKUP sm r of
                 NONE => r
               | SOME (c,id) => (c, SND r))
          (EL k PG0)
End

(* The hidden-position line split by frame; at P = K T it is
   cl_hidden_pos_apart's body. *)
Definition cl_hidden_pos_at_def:
  cl_hidden_pos_at P Xf g ro PG t <=>
    !stk PG1 G fn inst s r nm ops k.
      cl_point Xf g PG t stk PG1 G fn inst s /\ P stk /\
      cl_protected ro g PG r /\
      inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) /\
      k < LENGTH ops /\
      icf_invoke_layout Xf.ctx_functions inst = SOME (nm, SOME (SUC k)) ==>
      op_prov G (EL k ops) <> SOME r
End

(* (f), beside cl_overlap_called and cl_apart_called *)
Definition cr_hidden_called_def:
  cr_hidden_called X' g' ro PG' t m jr te <=>
    (run_blocks m X' g' t = IntRet jr te ==>
     cl_hidden_pos_at (\stk. stk <> []) X' g' ro PG' t)
End

(* (g) in the function's own frame, on the returning run, a
   write through an operand with no record, below the end of the fixed
   region, lies in a placed static site of the function. *)
Definition cr_unrecorded_write_placed_def:
  cr_unrecorded_write_placed psites eom X' g' PG' t m jr te <=>
    (run_blocks m X' g' t = IntRet jr te ==>
     !PG1 G fn inst s op i.
       cl_point X' g' PG' t [] PG1 G fn inst s /\ op_prov G op = NONE /\
       cl_writes inst s op i /\ i < eom ==>
       ?aid site. FLOOKUP psites aid = SOME site /\ cl_in_range site i)
End

(* (h) on the returning run, a dynamic allocation the function's own frame
   accesses lies apart from every protected range.  Sites and accesses are
   dyn_sep_def's, at the visits (c) speaks of. *)
Definition cr_dyn_apart_def:
  cr_dyn_apart X' g' ro PG' t m jr te <=>
    (run_blocks m X' g' t = IntRet jr te ==>
     !vs k gen off len b z r i.
       vs = frame_visits [] (trace_function m X' g' t) /\ k < LENGTH vs /\
       gen_access (roots_at vs k) (EL k vs) gen (off,len) /\
       ~visit_exempt (EL k vs) /\
       FLOOKUP (roots_at vs k).re_sites gen = SOME (b,z) /\
       cl_protected ro g' PG' r /\ cl_in_range (b,z) i ==>
       ~cl_in_range r i)
End

(* (g3) in the function's own frame, on the returning run, a write through an
   operand with no record, at or above the end of the fixed region, is an
   access of a dynamic allocation in the second form, at a visit (c) and (h)
   speak of. *)
Definition cr_unrecorded_write_dynamic_def:
  cr_unrecorded_write_dynamic eom X' g' PG' t m jr te <=>
    (run_blocks m X' g' t = IntRet jr te ==>
     !vs PG1 G fn inst s op i.
       vs = frame_visits [] (trace_function m X' g' t) /\
       cl_point X' g' PG' t [] PG1 G fn inst s /\ op_prov G op = NONE /\
       cl_writes inst s op i /\ eom <= i ==>
       ?k gen off len.
         k < LENGTH vs /\ ~visit_exempt (EL k vs) /\
         gen_access (roots_at vs k) (EL k vs) gen (off,len) /\
         off <= i /\ i < off + len)
End

(* (j) no own-frame write of the returning run is at a held exception. *)
Definition cr_write_no_exception_def:
  cr_write_no_exception X' g' PG' t m jr te <=>
    (run_blocks m X' g' t = IntRet jr te ==>
     !PG1 G tn fn inst s op i.
       frame_reachable_from F g' [] PG' FEMPTY entry_taint t X'
         [] PG1 G tn fn inst s /\
       cl_writes inst s op i ==>
       ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
       ~decode_read_at fn inst s)
End

(* (g4) in the function's own frame, on the returning run, a write through an
   operand with a record lies inside that record, and the record is on the
   chosen list. *)
Definition cr_recorded_write_inside_def:
  cr_recorded_write_inside X' g' PG' t m jr te <=>
    (run_blocks m X' g' t = IntRet jr te ==>
     !PG1 G fn inst s op q i.
       cl_point X' g' PG' t [] PG1 G fn inst s /\ op_prov G op = SOME q /\
       cl_writes inst s op i ==>
       MEM (SOME q) PG' /\ cl_in_range q i)
End

(* (h), entry side: a protected range ends at or below lo, the free pointer
   the function is entered with. *)
Definition cr_protected_below_entry_def:
  cr_protected_below_entry ro g' PG' (lo : num) <=>
    !r i. cl_protected ro g' PG' r /\ cl_in_range r i ==> i < lo
End

(* (j0) as (j), for form 37 g from s, over the reach with no decode_stop on
   the way. *)
Definition cr_src_write_no_exception_def:
  cr_src_write_no_exception C form g PG0 tn s <=>
    !m0 ir se.
      run_blocks m0 (all_at C form 37) (form 37 g) s = IntRet ir se ==>
      !PG1 G tn1 fn inst u op i.
        frame_reachable_while_from F (\G tn fn inst s. ~decode_stop G tn fn s)
          (form 37 g) [] PG0 FEMPTY tn s (all_at C form 37)
          [] PG1 G tn1 fn inst u /\
        cl_writes inst u op i ==>
        ~decode_stop G tn1 fn u /\ ~in_revert_forward fn u /\
        ~decode_read_at fn inst u
End

(* ===== The second header: the hand-off step =====

   Its hypotheses speak of form 37, of the pair and of the entry.  What the
   hand-off itself makes true at form 38 belongs to its proof:
   cr_bump_record, cr_bump_inside, cr_unrecorded_write_dynamic,
   cr_recorded_write_inside, and cr_dyn_apart through its run side. *)

Theorem cr_handoff_own_frame:
  !rpolicy C form Del g D vs' fmp eom gs0 sm lo stk PG G tn p fl ei s t
   PG0 PG' psites ro m jr te.
    run_blocks m (stretch_ctx C form 38 g) (form 38 g) t = IntRet jr te /\
    cr_src_recorded_write C form g PG0 eom s /\
    cr_handoff_step rpolicy C form g /\
    cr_handoff_callees Del C form g vs' fmp eom /\
    cr_handoff_root D C form g vs' fmp eom gs0 /\
    cr_handoff_entry D C form g vs' fmp eom gs0 sm lo stk PG G tn p fl ei s t /\
    cr_handoff_gas Del C form g s t /\
    cr_static_apart psites ro (form 38 g) PG' /\
    cr_entry_ext PG PG0 /\ cr_entry_tie sm PG0 PG' /\
    cr_unrecorded_write_placed psites eom (stretch_ctx C form 38 g)
      (form 38 g) PG' t m jr te /\
    cr_protected_below_entry ro (form 38 g) PG' lo /\
    cl_entry_list ro (form 38 g) PG' /\
    cr_write_no_exception (stretch_ctx C form 38 g) (form 38 g) PG' t m jr te /\
    cr_src_write_no_exception C form g PG0 tn s ==>
    cl_overlap_at (\stk. stk = []) (stretch_ctx C form 38 g) (form 38 g)
      ro PG' t /\
    cl_apart_at (\stk. stk = []) (stretch_ctx C form 38 g) (form 38 g)
      ro PG' t
Proof
  cheat
QED

(* ===== The third header: the placing step, form 36 to form 37 =====

   Both forms are uniform and both runs start at the one root state vs0.  The
   record list PG0 of form 37 is read off one snapshot of their pairing. *)

(* The stage and its context conditions *)
Definition cp_stage_def:
  cp_stage rpolicy view C form g eom <=>
    MEM g (ctx_fn_names C) /\
    ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view
      (all_at C form 36) (all_at C form 37) /\
    o1_ctx_shape_at ShapeO2 (all_at C form 36) /\
    o1_ctx_shape_at ShapeO2 (all_at C form 37) /\
    EVERY (o2_fn_row_djmp_inv 36) (all_at C form 36).ctx_functions /\
    (?names. callee_first names (all_at C form 36).ctx_functions) /\
    max_live_eom (all_at C form 37) = SOME eom
End

(* The root, at form 36, with o2_safe_cut at the whole run *)
Definition cp_root36_def:
  cp_root36 D lo C form vs0 <=>
    o1_run_state_ok vs0 /\ vs0.vs_allocas = FEMPTY /\
    dead_wf D /\
    o2_safe_cut D lo (SUC (LENGTH vs0.vs_gas_readings)) (all_at C form 36) vs0 /\
    fmp_variant_room NONE (all_at C form 37) vs0
End

(* The function's entry at form 37, from the same root *)
Definition cp_entry37_def:
  cp_entry37 C form g vs0 stk PG G tn ei s PG0 <=>
    frame_reachable F vs0 (all_at C form 37) stk PG G tn (form 37 g) ei s /\
    fn_entry_state (form 37 g) s /\ cr_entry_ext PG PG0
End

(* psites holds the placed sites of the function's own ALLOCAs and the
   reserved bytes below lo. *)
Definition cp_psites_cover_def:
  cp_psites_cover lo positions form g (psites : num |-> (num # num)) <=>
    (?k0. FLOOKUP psites k0 = SOME (0,lo)) /\
    !inst site.
      MEM inst (fn_insts (form 36 g)) /\ inst.inst_opcode = ALLOCA /\
      FLOOKUP positions (Allocation inst.inst_id) = SOME site ==>
      FLOOKUP psites inst.inst_id = SOME site
End

(* ===== One step of the landed coverage text ===== *)

(* The hypotheses are those of ptr_paired_history_coverage_safe, and the two
   disjunctions are its conclusion at ht and at ht ++ [zt].  The first
   outcome's pairing at ht is named outside, so the pairing at zt is known to
   extend it. *)
Theorem cp_paired_coverage_step:
  C.ctx_entry = Ct.ctx_entry /\
  LIST_REL (ptr_paired_code R lp positions) C.ctx_functions Ct.ctx_functions /\
  ptr_stage_placements Ct positions /\ vs.vs_vars = FEMPTY /\
  EVERY (\f. first_block_no_phi f /\ fn_inst_wf f /\
    EVERY bb_well_formed f.fn_blocks /\
    (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
      IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))) C.ctx_functions /\
  EVERY (\g. ALL_DISTINCT (fn_labels g)) Ct.ctx_functions /\
  (!f g. ptr_paired_code R lp positions f g ==> g.fn_name = f.fn_name) /\
  (!h a ht at done tokens registry births PT TG saved entries H calls ws.
    ptr_paired_prefix R lp positions lo vs C Ct
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done /\
    decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
    decode_stop at.po_prov at.po_taint at.po_fn at.po_state) /\
  (!h a ht at done tokens registry births PT TG saved entries H calls ws zt.
    ptr_paired_prefix R lp positions lo vs C Ct
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done /\
    a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
    at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst /\
    ~in_revert_forward a.po_fn a.po_state /\
    frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
      vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
    ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
    ptr_chrono_step Ct at zt ==>
    ?delta z tokens' registry' births' PT' TG' saved' entries' snapshots calls' ws'.
      delta <> [] /\ LENGTH snapshots = LENGTH delta /\
      ptr_paired_prefix R lp positions lo vs C Ct
        (h ++ delta) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
        tokens' registry' births' PT' TG' saved' entries'
        (H ++ snapshots) calls' ws' /\
      z.po_state.vs_inst_idx = zt.po_state.vs_inst_idx /\
      zt.po_inst = concretize_inst_with_positions (lp z.po_fn) z.po_inst) /\
  ptr_chrono_history vs Ct ht at /\ ptr_chrono_step Ct at zt /\
  ((ptr_paired_prefix R lp positions lo vs C Ct
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~in_revert_forward (EL n h).po_fn (EL n h).po_state) done /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done /\
    frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
      vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
    a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
    at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst) \/
   (?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
     revert_forward_pair bb i j /\
     i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j) \/
   (?bb. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
     pure_decode_run (DROP at.po_state.vs_inst_idx bb.bb_instructions) at.po_state /\
     EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT ht))) ==>
  (?delta z tokens' registry' births' PT' TG' saved' entries' snapshots calls' ws'.
    delta <> [] /\ LENGTH snapshots = LENGTH delta /\
    ptr_paired_prefix R lp positions lo vs C Ct
      (h ++ delta) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
      tokens' registry' births' PT' TG' saved' entries'
      (H ++ snapshots) calls' ws' /\
    EVERY (\n. ~in_revert_forward (EL n (h ++ delta)).po_fn (EL n (h ++ delta)).po_state) (done ++ [LENGTH h - 1]) /\
    EVERY (\n. ~decode_stop (EL n (h ++ delta)).po_prov (EL n (h ++ delta)).po_taint
                           (EL n (h ++ delta)).po_fn (EL n (h ++ delta)).po_state) (done ++ [LENGTH h - 1]) /\
    frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
      vs C z.po_stack z.po_params z.po_prov z.po_taint z.po_fn z.po_inst z.po_state /\
    z.po_state.vs_inst_idx = zt.po_state.vs_inst_idx /\
    zt.po_inst = concretize_inst_with_positions (lp z.po_fn) z.po_inst) \/
  (?bb i j. lookup_block zt.po_state.vs_current_bb zt.po_fn.fn_blocks = SOME bb /\
    revert_forward_pair bb i j /\
    i < zt.po_state.vs_inst_idx /\ zt.po_state.vs_inst_idx <= j) \/
  (?bb. lookup_block zt.po_state.vs_current_bb zt.po_fn.fn_blocks = SOME bb /\
    pure_decode_run (DROP zt.po_state.vs_inst_idx bb.bb_instructions) zt.po_state /\
    EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT (ht ++ [zt])))
Proof
  cheat
QED

(* ===== What the restarted run asks of a history and of its pairing ===== *)

(* A point with index 0 and no previous block is the root, or was entered by a
   call. *)
Theorem cp_entry_sample_root_or_call:
  !vs X h a.
    ptr_chrono_history vs X h a /\
    a.po_state.vs_inst_idx = 0 /\ a.po_state.vs_prev_bb = NONE ==>
    a.po_prov = FEMPTY /\
    (h = [a] \/
     ?h' b. h = h' ++ [a] /\ ptr_chrono_history vs X h' b /\
            LENGTH a.po_stack = SUC (LENGTH b.po_stack))
Proof
  cheat
QED

(* At the end of a pairing a parameter has no target record and source tag at
   once, and a variable with either has a source record. *)
Theorem cp_pairing_record_support:
  !rpolicy view C form g D lo eom vs0 R lp positions
   h a ht at done tokens registry births PT TG saved entries H calls ws.
    cp_stage rpolicy view C form g eom /\
    cp_root36 D lo C form vs0 /\
    EVERY (\f. !i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
        IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))
      (all_at C form 36).ctx_functions /\
    ptr_paired_prefix R lp positions lo vs0
      (all_at C form 36) (all_at C form 37)
      h a ht at done tokens registry births PT TG saved entries H calls ws ==>
    (!k. k < LENGTH at.po_params /\ IS_SOME (EL k at.po_params) ==>
         EL k PT = NONE) /\
    !v. IS_SOME (FLOOKUP TG v) \/ IS_SOME (FLOOKUP at.po_prov v) ==>
        IS_SOME (FLOOKUP a.po_prov v)
Proof
  cheat
QED

(* Placing leaves the PHI prefix of a block alone. *)
Theorem cp_phis_prov_placed:
  !lps prev G insts.
    phis_prov prev G (MAP (concretize_inst_with_positions lps) insts) =
    phis_prov prev G insts
Proof
  cheat
QED

(* The records of a restarted point against the target observation at of the
   root history and the source tags of its snapshot: a record is a record of
   at, or the placed site of a tag one of callers owns.  The three parts are
   the current map and parameters, and each restarted frame's. *)
Definition cp_record_relation_def:
  cp_record_relation (positions : allocation |-> (num # num)) callers
      stk1 PG1 G1 at (tokens : num list,registry : num |-> ir_function,
        births : (num # num) |-> (num # num),PT,TG,saved,
        entries : num |-> num) <=>
    let rel = (\rec tgt tag. !r.
          rec = SOME r <=>
          tgt = SOME r \/
          ?token aid. tag = SOME (token,aid) /\ MEM token callers /\
                      FLOOKUP positions (Allocation aid) = SOME r);
        rels = (\P1 M1 Pt Mt (PT',TG').
          LENGTH P1 = LENGTH Pt /\ LENGTH PT' = LENGTH Pt /\
          (!k. k < LENGTH P1 ==> rel (EL k P1) (EL k Pt) (EL k PT')) /\
          !v. rel (FLOOKUP M1 v) (FLOOKUP Mt v) (FLOOKUP TG' v))
    in
      rels PG1 G1 at.po_params at.po_prov (PT,TG) /\
      LENGTH stk1 <= LENGTH at.po_stack /\
      LENGTH saved = LENGTH at.po_stack /\
      !k. k < LENGTH stk1 ==>
          rels (EL k stk1).cf_params (EL k stk1).cf_prov
            (EL k at.po_stack).cf_params (EL k at.po_stack).cf_prov
            (EL k saved)
End

(* ===== The restarted run on a chosen root history ===== *)

(* ht0 ends at an entry of form 37 g and is paired; the pairing's last snapshot
   is fixed with PG0 before the restarted point.  A point of the run restarted
   at that entry is the end of an extension of ht0, and there one of the three
   outcomes of ptr_paired_history_coverage_safe holds.  In the first the
   pairing keeps the entry's snapshot, the point's records are related to it,
   and the frame of the entry has parameters PG0 and only records of PG0 or
   from eom on. *)
Theorem cp_restart_paired_history:
  !rpolicy view C form g D lo eom vs0 R lp positions stk PG G tn ei s
   h0 a0 ht0 done0 tokens_e registry_e births_e PT_e TG_e saved_e entries_e
   H0 calls0 ws0 PG0.
    cp_stage rpolicy view C form g eom /\
    cp_root36 D lo C form vs0 /\
    fn_entry_state (form 37 g) s /\
    ptr_paired_prefix R lp positions lo vs0
      (all_at C form 36) (all_at C form 37)
      h0 a0 ht0 (ptr_observe stk PG G tn (form 37 g) ei s) done0
      tokens_e registry_e births_e PT_e TG_e saved_e entries_e
      H0 calls0 ws0 /\
    EVERY (\n. ~in_revert_forward (EL n h0).po_fn (EL n h0).po_state) done0 /\
    EVERY (\n. ~decode_stop (EL n h0).po_prov (EL n h0).po_taint
                           (EL n h0).po_fn (EL n h0).po_state) done0 /\
    LENGTH PG0 = LENGTH PG /\
    (!k. k < LENGTH PG0 ==>
         EL k PG0 =
         case EL k PG of
           SOME r => SOME r
         | NONE =>
             (case EL k PT_e of
                NONE => NONE
              | SOME (token : num,aid) =>
                  FLOOKUP positions (Allocation aid))) /\
    (!h a ht at done tokens registry births PT TG saved entries H calls ws.
      ptr_paired_prefix R lp positions lo vs0
        (all_at C form 36) (all_at C form 37)
        h a ht at done tokens registry births PT TG saved entries H calls ws /\
      EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                             (EL n h).po_fn (EL n h).po_state) done /\
      decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
      decode_stop at.po_prov at.po_taint at.po_fn at.po_state) /\
    (!h a ht at done tokens registry births PT TG saved entries H calls ws zt.
      ptr_paired_prefix R lp positions lo vs0
        (all_at C form 36) (all_at C form 37)
        h a ht at done tokens registry births PT TG saved entries H calls ws /\
      EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                             (EL n h).po_fn (EL n h).po_state) done /\
      a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
      at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst /\
      ~in_revert_forward a.po_fn a.po_state /\
      frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
        vs0 (all_at C form 36) a.po_stack a.po_params a.po_prov a.po_taint
        a.po_fn a.po_inst a.po_state /\
      ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
      ptr_chrono_step (all_at C form 37) at zt ==>
      ?delta z tokens' registry' births' PT' TG' saved' entries' snapshots
       calls' ws'.
        delta <> [] /\ LENGTH snapshots = LENGTH delta /\
        ptr_paired_prefix R lp positions lo vs0
          (all_at C form 36) (all_at C form 37)
          (h ++ delta) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
          tokens' registry' births' PT' TG' saved' entries'
          (H ++ snapshots) calls' ws' /\
        z.po_state.vs_inst_idx = zt.po_state.vs_inst_idx /\
        zt.po_inst = concretize_inst_with_positions (lp z.po_fn) z.po_inst) /\
    LIST_REL (ptr_paired_code R lp positions)
      (all_at C form 36).ctx_functions (all_at C form 37).ctx_functions /\
    ptr_stage_placements (all_at C form 37) positions /\
    EVERY (\f. !i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
        IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))
      (all_at C form 36).ctx_functions /\
    (!f f'. ptr_paired_code R lp positions f f' ==> f'.fn_name = f.fn_name) ==>
    !stk1 PG1 G1 tn1 fn inst u.
      frame_reachable_from F (form 37 g) [] PG0 FEMPTY entry_taint s
        (all_at C form 37) stk1 PG1 G1 tn1 fn inst u ==>
      ?ext at stk1'.
        ptr_chrono_history vs0 (all_at C form 37) (ht0 ++ ext) at /\
        at.po_fn = fn /\ at.po_inst = inst /\ at.po_state = u /\
        at.po_stack = stk1' ++ stk /\
        LIST_REL (\f' f. f'.cf_fn = f.cf_fn /\ f'.cf_inst = f.cf_inst /\
                         f'.cf_state = f.cf_state) stk1' stk1 /\
        ((?h a done tokens registry births PT TG saved entries H calls ws
           pre Gb.
           ptr_paired_prefix R lp positions lo vs0
             (all_at C form 36) (all_at C form 37)
             h a (ht0 ++ ext) at done tokens registry births PT TG saved
             entries H calls ws /\
           EVERY (\n. ~in_revert_forward (EL n h).po_fn (EL n h).po_state) done /\
           EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                                  (EL n h).po_fn (EL n h).po_state) done /\
           frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
             vs0 (all_at C form 36) a.po_stack a.po_params a.po_prov a.po_taint
             a.po_fn a.po_inst a.po_state /\
           a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
           at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst /\
           EL (LENGTH ht0 - 1) H =
             (tokens_e,registry_e,births_e,PT_e,TG_e,saved_e,entries_e) /\
           tokens = pre ++ tokens_e /\ LENGTH pre = LENGTH stk1 /\
           cp_record_relation positions (TL tokens_e) stk1 PG1 G1 at
             (tokens,registry,births,PT,TG,saved,entries) /\
           LAST ((PG1,G1) :: MAP (\f. (f.cf_params,f.cf_prov)) stk1) =
             (PG0,Gb) /\
           !v b sz. FLOOKUP Gb v = SOME (b,sz) /\ b < eom ==>
                    MEM (SOME (b,sz)) PG0) \/
         (?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
           revert_forward_pair bb i j /\
           i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j) \/
         (?bb. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
           pure_decode_run (DROP at.po_state.vs_inst_idx bb.bb_instructions) at.po_state /\
           EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT (ht0 ++ ext))))
Proof
  cheat
QED

(* ===== The placing header ===== *)

(* The view is the O2 walk view of cml_cut_stage.  The paired prefix is the
   one at the entry itself, with the two guards of the first outcome of
   ptr_paired_history_coverage_safe; its last snapshot is the entry's, and PG0
   is read off it as in cp_restart_paired_history above.  After it come the
   premises of ptr_paired_history_coverage_safe with no giver at the O2
   rules. *)
Theorem cp_placing_own_entry:
  !rpolicy C form g D lo eom vs0 R lp positions stk PG G tn ei s
   h0 a0 ht0 done0 tokens_e registry_e births_e PT_e TG_e saved_e entries_e
   H0 calls0 ws0 PG0 psites m jr se.
    cp_stage rpolicy
      (walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37
         (DROP 37 o2_fn_passes)) C form g eom /\
    cp_root36 D lo C form vs0 /\
    cp_entry37 C form g vs0 stk PG G tn ei s PG0 /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs0 (all_at C form 37) stk PG G tn (form 37 g) ei s /\
    ~decode_stop G tn (form 37 g) s /\
    ptr_paired_prefix R lp positions lo vs0
      (all_at C form 36) (all_at C form 37)
      h0 a0 ht0 (ptr_observe stk PG G tn (form 37 g) ei s) done0
      tokens_e registry_e births_e PT_e TG_e saved_e entries_e
      H0 calls0 ws0 /\
    EVERY (\n. ~in_revert_forward (EL n h0).po_fn (EL n h0).po_state) done0 /\
    EVERY (\n. ~decode_stop (EL n h0).po_prov (EL n h0).po_taint
                           (EL n h0).po_fn (EL n h0).po_state) done0 /\
    LENGTH PG0 = LENGTH PG /\
    (!k. k < LENGTH PG0 ==>
         EL k PG0 =
         case EL k PG of
           SOME r => SOME r
         | NONE =>
             (case EL k PT_e of
                NONE => NONE
              | SOME (token : num,aid) =>
                  FLOOKUP positions (Allocation aid))) /\
    (!h a ht at done tokens registry births PT TG saved entries H calls ws.
      ptr_paired_prefix R lp positions lo vs0
        (all_at C form 36) (all_at C form 37)
        h a ht at done tokens registry births PT TG saved entries H calls ws /\
      EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                             (EL n h).po_fn (EL n h).po_state) done /\
      decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
      decode_stop at.po_prov at.po_taint at.po_fn at.po_state) /\
    (!h a ht at done tokens registry births PT TG saved entries H calls ws zt.
      ptr_paired_prefix R lp positions lo vs0
        (all_at C form 36) (all_at C form 37)
        h a ht at done tokens registry births PT TG saved entries H calls ws /\
      EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                             (EL n h).po_fn (EL n h).po_state) done /\
      a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
      at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst /\
      ~in_revert_forward a.po_fn a.po_state /\
      frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
        vs0 (all_at C form 36) a.po_stack a.po_params a.po_prov a.po_taint
        a.po_fn a.po_inst a.po_state /\
      ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
      ptr_chrono_step (all_at C form 37) at zt ==>
      ?delta z tokens' registry' births' PT' TG' saved' entries' snapshots
       calls' ws'.
        delta <> [] /\ LENGTH snapshots = LENGTH delta /\
        ptr_paired_prefix R lp positions lo vs0
          (all_at C form 36) (all_at C form 37)
          (h ++ delta) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
          tokens' registry' births' PT' TG' saved' entries'
          (H ++ snapshots) calls' ws' /\
        z.po_state.vs_inst_idx = zt.po_state.vs_inst_idx /\
        zt.po_inst = concretize_inst_with_positions (lp z.po_fn) z.po_inst) /\
    LIST_REL (ptr_paired_code R lp positions)
      (all_at C form 36).ctx_functions (all_at C form 37).ctx_functions /\
    ptr_stage_placements (all_at C form 37) positions /\
    EVERY (\f. !i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
        IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))
      (all_at C form 36).ctx_functions /\
    (!f f'. ptr_paired_code R lp positions f f' ==> f'.fn_name = f.fn_name) /\
    cp_psites_cover lo positions form g psites /\
    cr_src_write_no_exception C form g PG0 tn s ==>
    cr_src_recorded_write C form g PG0 eom s /\
    cr_unrecorded_write_placed psites eom (all_at C form 37) (form 37 g)
      PG0 s m jr se
Proof
  cheat
QED
