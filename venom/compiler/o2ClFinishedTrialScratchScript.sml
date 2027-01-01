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
  concretizePtrPairedFields concretizePtrPairedPrefix concretizePtrHistoryCoverage
  contextCodegenRel decodeAbortDefs decodeStopReach lowerDloadPtrForward
  concretizePtrTagSupport
  o2ConcretizeSharedPilotScratch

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
    concretize_view_mems_kept view (all_at C form 37) /\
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

(* ===== What the restarted run asks of a history and of its pairing ===== *)

Theorem cp_entry_sample_last_edge[local]:
  !X b a.
    ptr_chrono_step X b a /\
    a.po_state.vs_inst_idx = 0 /\ a.po_state.vs_prev_bb = NONE ==>
    a.po_prov = FEMPTY /\
    LENGTH a.po_stack = SUC (LENGTH b.po_stack)
Proof
  simp[Once ptr_chrono_step_cases] >>
  rpt strip_tac >> gvs[ptr_observe_def] >>
  rename1 `step_inst fuel X term u = OK post` >>
  `term.inst_opcode <> INVOKE` by
    metis_tac[venomExecProofsTheory.is_terminator_not_invoke] >>
  `step_inst_base term u = OK post` by fs[step_inst_non_invoke] >>
  `post.vs_prev_bb = SOME u.vs_current_bb` by
    metis_tac[venomExecProofsTheory.step_inst_base_term_prev_bb] >>
  drule frameCfgBoundaryTheory.enters_block_control_labels >> simp[]
QED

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
  rpt gen_tac >> strip_tac >>
  drule ptr_chrono_history_end >> strip_tac >>
  Cases_on `h` using SNOC_CASES >- fs[] >>
  gvs[SNOC_APPEND] >>
  rename1 `ptr_chrono_history vs X (pre ++ [a]) a` >>
  Cases_on `pre = []`
  >- (fs[] >>
      drule concretizePtrPairedRootTheory.ptr_chrono_root_inversion >>
      strip_tac >>
      qpat_x_assum `a = ptr_observe _ _ _ _ _ _ _`
        (mp_tac o Q.AP_TERM `\obs. obs.po_prov`) >>
      simp[ptr_observe_def]) >>
  qabbrev_tac `k = PRE (LENGTH pre)` >>
  `0 < LENGTH pre` by (Cases_on `pre` >> fs[]) >>
  `k < LENGTH pre /\ SUC k = LENGTH pre` by
    (simp[Abbr `k`] >> decide_tac) >>
  `ptr_chrono_history vs X pre (EL k pre)` by
    (drule concretizePtrStructuralTraceTheory.ptr_chrono_history_prefix >>
     disch_then (qspec_then `k` mp_tac) >>
     simp[TAKE_APPEND1, EL_APPEND_EQN]) >>
  `ptr_chrono_step X (EL k pre) a` by
    (qpat_assum `ptr_chrono_history vs X (pre ++ [a]) a`
       (mp_tac o MATCH_MP concretizePtrLifetimeTheory.ptr_chrono_history_adjacent) >>
     disch_then (qspec_then `k` mp_tac) >>
     simp[EL_APPEND_EQN]) >>
  drule_all cp_entry_sample_last_edge >> strip_tac >>
  simp[] >> qexists_tac `EL k pre` >> simp[]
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
      h a ht at done tokens registry births PT TG saved entries H calls ws /\
    EVERY (\n. ~in_revert_forward (EL n h).po_fn (EL n h).po_state) done /\
    EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                           (EL n h).po_fn (EL n h).po_state) done ==>
    LENGTH PT = LENGTH a.po_params /\ LENGTH a.po_params = LENGTH at.po_params /\
    (!k site. k < LENGTH a.po_params /\ EL k at.po_params = SOME site ==>
         EL k a.po_params = SOME site /\ EL k PT = NONE) /\
    (!v site. FLOOKUP at.po_prov v = SOME site ==>
         FLOOKUP a.po_prov v = SOME site /\ FLOOKUP TG v = NONE) /\
    (!v site. FLOOKUP TG v = NONE /\ FLOOKUP a.po_prov v = SOME site ==>
         FLOOKUP at.po_prov v = SOME site)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `cp_stage _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [cp_stage_def]) >>
  qpat_x_assum `cp_root36 _ _ _ _ _` (strip_assume_tac o REWRITE_RULE
    [cp_root36_def, o2_safe_cut_def, o1PassContractTheory.o1_run_state_ok_def]) >>
  qabbrev_tac `Xs = all_at C form 36` >> qabbrev_tac `Xt = all_at C form 37` >>
  `ptr_discipline_upto_of F fn_concretize_ptr_ok lo
      (SUC (LENGTH vs0.vs_gas_readings)) Xs vs0` by
    (fs[ptr_run_where_def, o1SafeUptoOfTheory.ptr_discipline_upto_of_def] >>
     conj_tac >-
       (qexists_tac `P` >> fs[listTheory.EVERY_MEM] >> metis_tac[o2_ptr_ok_concretize_clause]) >>
     first_assum ACCEPT_TAC) >>
  `o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo
      (SUC (LENGTH vs0.vs_gas_readings)) Xs vs0` by simp[o1SafeUptoOfTheory.o1_ptr_safe_upto_of_def] >>
  `EVERY wf_function Xs.ctx_functions` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def,
       listTheory.EVERY_MEM] >>
  `EVERY wf_ssa Xs.ctx_functions /\ EVERY all_reachable Xs.ctx_functions` by
    (qpat_assum `EVERY (o2_fn_row_djmp_inv 36) _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o2FnRowCheckTheory.o2_fn_row_djmp_inv_def, o2FnRowCheckTheory.o2_fn_row_def,
          listTheory.EVERY_MEM] >> metis_tac[]) >>
  `EVERY ssa_form Xs.ctx_functions` by fs[venomWfTheory.wf_ssa_def, listTheory.EVERY_MEM] >>
  `EVERY fn_defs_reach_uses Xs.ctx_functions` by
    (qpat_assum `EVERY wf_ssa _` mp_tac >> qpat_assum `EVERY wf_function _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[listTheory.EVERY_MEM] >> metis_tac[venomWfPropsTheory.wf_ssa_defs_reach_uses]) >>
  `mem_inv raw_mem_ok Xs vs0` by
    (qpat_assum `mem_inv _ Xs vs0` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[unitMemInvTheory.mem_inv_raw_reachable] >> metis_tac[]) >>
  `alloca_frontier_upto (SUC (LENGTH vs0.vs_gas_readings)) Xs vs0` by
    (qpat_assum `EVERY wf_function _` mp_tac >> qpat_assum `mem_inv raw_mem_ok _ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[o1SafeUptoTheory.mem_inv_raw_alloca_frontier_upto]) >>
  `eom <= w2n vs0.vs_initial_fmp` by fs[o1PassContractTheory.fmp_variant_room_def] >>
  mp_tac (Q.INST [`C` |-> `Xs`, `C'` |-> `Xt`, `vs` |-> `vs0`, `endpoint` |-> `a`,
    `n` |-> `SUC (LENGTH vs0.vs_gas_readings)`]
    (SPEC_ALL gasFocusConcretizeGhostCutHistoryTheory.focus_concretize_cut_ghost_endpoint_ptr_safe)) >>
  (impl_tac >- fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components]) >>
  strip_tac >> drule concretizePtrDallocaGhostInterfaceTheory.ptr_dalloca_ghost_sample_active_fields >>
  strip_tac >> rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* Placing leaves the PHI prefix of a block alone. *)
Theorem cp_phis_prov_placed:
  !lps prev G insts.
    phis_prov prev G (MAP (concretize_inst_with_positions lps) insts) =
    phis_prov prev G insts
Proof
  Induct_on `insts` >>
  simp[phis_prov_def, concretizeStepStructureTheory.concretize_positions_phi] >>
  rpt gen_tac >> IF_CASES_TAC >>
  simp[concretizeStepStructureTheory.concretize_positions_phi]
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

Theorem cp_rel_set_prov[local]:
  (!v. rel (FLOOKUP G1 v) (FLOOKUP G2 v) (FLOOKUP G3 v)) /\
  rel NONE NONE NONE /\ rel p1 p2 p3 ==>
  !v. rel (FLOOKUP (set_prov G1 outs p1) v)
          (FLOOKUP (set_prov G2 outs p2) v)
          (FLOOKUP (set_prov G3 outs p3) v)
Proof
  strip_tac >> gen_tac >> Cases_on `outs` >> simp[set_prov_def, FLOOKUP_DRESTRICT] >>
  Cases_on `t` >> simp[set_prov_def, FLOOKUP_DRESTRICT] >>
  Cases_on `p1` >> Cases_on `p2` >> Cases_on `p3` >>
  simp[set_prov_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >>
  rpt IF_CASES_TAC >> gvs[]
QED

Theorem cp_rel_op_prov[local]:
  (!v. rel (FLOOKUP G1 v) (FLOOKUP G2 v) (FLOOKUP G3 v)) /\ rel NONE NONE NONE ==>
  !op. rel (op_prov G1 op) (op_prov G2 op) (op_prov G3 op)
Proof
  strip_tac >> Cases >> simp[op_prov_def]
QED

Theorem cp_rel_phis_prov[local]:
  (!v. rel (FLOOKUP G1 v) (FLOOKUP G2 v) (FLOOKUP G3 v)) /\ rel NONE NONE NONE ==>
  !prev is v. rel (FLOOKUP (phis_prov prev G1 is) v)
                 (FLOOKUP (phis_prov prev G2 is) v)
                 (FLOOKUP (phis_prov prev G3 is) v)
Proof
  strip_tac >> gen_tac >> Induct >> simp[phis_prov_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  irule cp_rel_set_prov >> simp[] >>
  Cases_on `prev` >> simp[phi_prov_def] >>
  Cases_on `resolve_phi x h.inst_operands` >> simp[] >> metis_tac[cp_rel_op_prov]
QED

Theorem cp_tagged_next_fields[local]:
  ptr_tagged_chrono_step C token a z PT TG saved PT' TG' saved' /\
  LENGTH a.po_stack = LENGTH z.po_stack /\ ~is_terminator a.po_inst.inst_opcode ==>
  PT' = PT /\ saved' = saved /\
  TG' = ptr_tagged_step token PT TG a.po_inst z.po_state
Proof
  simp[Once concretizePtrSourceOwnershipTheory.ptr_tagged_chrono_step_cases] >>
  rpt strip_tac >> gvs[ptr_observe_def, concretizePtrSourceOwnershipTheory.ptr_tagged_step_def, step_prov_def,
                      out_prov_def, lookup_var_def]
QED

Theorem cp_source_inst_wf[local]:
  ptr_chrono_history vs C h a /\ EVERY fn_inst_wf C.ctx_functions ==>
  inst_wf a.po_inst /\ MEM a.po_inst (fn_insts a.po_fn) /\ MEM a.po_fn C.ctx_functions
Proof
  strip_tac >> drule ptr_chrono_history_reachable >>
  simp[ptr_observation_reachable_def] >> strip_tac >>
  drule concretizePtrOperationalOpcodesTheory.ptr_frame_context_membership >> strip_tac >>
  drule o1LowerDloadGhostTheory.frame_reachable_active_inst >> strip_tac >>
  drule contextActiveInstPropsTheory.active_inst_mem_fn_insts >> strip_tac >>
  fs[EVERY_MEM, fn_inst_wf_def, fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> metis_tac[]
QED

Theorem cp_concrete_shape[local]:
  inst_wf i /\ (i.inst_opcode = ALLOCA ==> IS_SOME (FLOOKUP ps (Allocation i.inst_id))) ==>
  (concretize_inst_with_positions ps i).inst_opcode <> ALLOCA /\
  (is_terminator (concretize_inst_with_positions ps i).inst_opcode <=> is_terminator i.inst_opcode) /\
  ((concretize_inst_with_positions ps i).inst_opcode = INVOKE <=> i.inst_opcode = INVOKE)
Proof
  Cases_on `i.inst_opcode = ALLOCA` >> simp[concretizeMemLocDefsTheory.concretize_inst_with_positions_def] >>
  simp[inst_wf_def] >> Cases_on `i.inst_outputs` >> simp[] >>
  Cases_on `t` >> simp[] >> Cases_on `FLOOKUP ps (Allocation i.inst_id)` >>
  simp[passSharedDefsTheory.mk_assign_inst_def, is_terminator_def]
QED

Theorem cp_rel_first_prov[local]:
  (!op. rel (op_prov G1 op) (op_prov G2 op) (op_prov G3 op)) /\
  (!op. op_prov G0 op = NONE ==>
    op_prov G1 op = NONE /\ op_prov G2 op = NONE /\ op_prov G3 op = NONE) /\
  rel NONE NONE NONE /\
  (inst.inst_opcode = ASSIGN \/ inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
  inst_wf inst /\
  (!x y. inst.inst_operands = [x;y] ==> op_prov G0 x = NONE \/ op_prov G0 y = NONE) ==>
  rel (first_prov G1 inst.inst_operands) (first_prov G2 inst.inst_operands)
      (first_prov G3 inst.inst_operands)
Proof
  strip_tac >>
  `!p:(num # num) option. (case p of NONE => NONE | SOME r => SOME r) = p` by (Cases >> simp[]) >>
  fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  rpt (qpat_x_assum `?x. _` strip_assume_tac) >> gvs[first_prov_def] >>
  rename1 `inst.inst_operands = [x;y]` >>
  `(op_prov G1 x = NONE /\ op_prov G2 x = NONE /\ op_prov G3 x = NONE) \/
    (op_prov G1 y = NONE /\ op_prov G2 y = NONE /\ op_prov G3 y = NONE)` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  qpat_assum `!op. rel _ _ _` (qspec_then `x` mp_tac) >>
  qpat_assum `!op. rel _ _ _` (qspec_then `y` mp_tac) >>
  gvs[first_prov_def] >>
  Cases_on `op_prov G1 x` >> Cases_on `op_prov G2 x` >> Cases_on `op_prov G3 x` >> gvs[]
QED

Theorem cp_rel_next_prov[local]:
  (!v. rel (FLOOKUP G1 v) (FLOOKUP G2 v) (FLOOKUP G3 v)) /\
  rel NONE NONE NONE /\ (!r. rel r r NONE) /\ (!aid. rel NONE NONE (SOME (token,aid))) /\
  LENGTH P1 = LENGTH P2 /\ LENGTH P3 = LENGTH P2 /\
  (!k. k < LENGTH P1 ==> rel (EL k P1) (EL k P2) (EL k P3)) /\
  ((inst.inst_opcode = ASSIGN \/ inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) ==>
     rel (first_prov G1 inst.inst_operands) (first_prov G2 inst.inst_operands)
       (first_prov G3 inst.inst_operands)) /\
  inst_wf inst /\
  (inst.inst_opcode = ALLOCA ==> IS_SOME (FLOOKUP ps (Allocation inst.inst_id))) ==>
  !v. rel (FLOOKUP (step_prov P1 G1 (concretize_inst_with_positions ps inst) s) v)
          (FLOOKUP (step_prov P2 G2 (concretize_inst_with_positions ps inst) s) v)
          (FLOOKUP (ptr_tagged_step token P3 G3 inst t) v)
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (fs[inst_wf_def] >> Cases_on `inst.inst_outputs` >> gvs[] >>
      Cases_on `FLOOKUP ps (Allocation inst.inst_id)` >>
      gvs[concretizeMemLocDefsTheory.concretize_inst_with_positions_def, passSharedDefsTheory.mk_assign_inst_def,
          concretizePtrSourceOwnershipTheory.ptr_tagged_step_def, step_prov_def,
          out_prov_def, first_prov_def, op_prov_def] >>
      irule cp_rel_set_prov >> simp[] >> Cases_on `FLOOKUP t.vs_allocas inst.inst_id` >> simp[]) >>
  simp[concretizeMemLocDefsTheory.concretize_inst_with_positions_def, concretizePtrSourceOwnershipTheory.ptr_tagged_step_def,
       step_prov_def] >> Cases_on `inst.inst_opcode = DALLOCA` >> simp[] >>
  irule cp_rel_set_prov >> simp[out_prov_def] >>
  Cases_on `inst.inst_opcode = PARAM` >> simp[]
  >- (fs[inst_wf_def] >> rpt (qpat_x_assum `?idx. _` strip_assume_tac) >> simp[] >> IF_CASES_TAC >> simp[]) >>
  IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Theorem cp_current_next[local]:
  LENGTH P1 = LENGTH P2 /\ LENGTH P3 = LENGTH P2 /\
  (!k r. k < LENGTH P1 ==> (EL k P1 = SOME r <=>
    EL k P2 = SOME r \/ ?tok aid. EL k P3 = SOME (tok,aid) /\
      MEM tok callers /\ FLOOKUP positions (Allocation aid) = SOME r)) /\
  (!v r. FLOOKUP G1 v = SOME r <=> FLOOKUP G2 v = SOME r \/
    ?tok aid. FLOOKUP G3 v = SOME (tok,aid) /\
      MEM tok callers /\ FLOOKUP positions (Allocation aid) = SOME r) /\
  (!v. IS_SOME (FLOOKUP G2 v) \/ IS_SOME (FLOOKUP G3 v) ==> IS_SOME (FLOOKUP G0 v)) /\
  (!x y. (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\ inst.inst_operands = [x;y] ==>
    op_prov G0 x = NONE \/ op_prov G0 y = NONE) /\
  ~MEM token callers /\ inst_wf inst /\
  (inst.inst_opcode = ALLOCA ==> IS_SOME (FLOOKUP ps (Allocation inst.inst_id))) ==>
  !v r. FLOOKUP (step_prov P1 G1 (concretize_inst_with_positions ps inst) s) v = SOME r <=>
    FLOOKUP (step_prov P2 G2 (concretize_inst_with_positions ps inst) s) v = SOME r \/
    ?tok aid. FLOOKUP (ptr_tagged_step token P3 G3 inst t) v = SOME (tok,aid) /\
       MEM tok callers /\ FLOOKUP positions (Allocation aid) = SOME r
Proof
  strip_tac >>
  qabbrev_tac `rel = \rec tgt tag. !r. rec = SOME r <=> tgt = SOME r \/
    ?tok aid. tag = SOME (tok,aid) /\ MEM tok callers /\ FLOOKUP positions (Allocation aid) = SOME r` >>
  `!v. rel (FLOOKUP G1 v) (FLOOKUP G2 v) (FLOOKUP G3 v)` by fs[Abbr `rel`] >>
  `rel NONE NONE NONE /\ (!r. rel r r NONE) /\ (!aid. rel NONE NONE (SOME (token,aid)))` by
    simp[Abbr `rel`] >>
  `!op. rel (op_prov G1 op) (op_prov G2 op) (op_prov G3 op)` by metis_tac[cp_rel_op_prov] >>
  `!op. op_prov G0 op = NONE ==>
     op_prov G1 op = NONE /\ op_prov G2 op = NONE /\ op_prov G3 op = NONE` by
    (Cases >> simp[op_prov_def] >> strip_tac >>
     `FLOOKUP G2 s = NONE /\ FLOOKUP G3 s = NONE` by
       (Cases_on `FLOOKUP G2 s` >> Cases_on `FLOOKUP G3 s` >> gvs[] >>
        qpat_assum `!v. IS_SOME (FLOOKUP G2 v) \/ IS_SOME (FLOOKUP G3 v) ==> IS_SOME (FLOOKUP G0 v)`
          (qspec_then `s` mp_tac) >> simp[]) >>
     simp[] >> qpat_assum `!v. rel _ _ _` (qspec_then `s` mp_tac) >>
     Cases_on `FLOOKUP G1 s` >> simp[Abbr `rel`]) >>
  `(inst.inst_opcode = ASSIGN \/ inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) ==>
    rel (first_prov G1 inst.inst_operands) (first_prov G2 inst.inst_operands) (first_prov G3 inst.inst_operands)` by
    (strip_tac >> irule cp_rel_first_prov >> simp[] >> qexists_tac `G0` >> simp[] >>
     rpt strip_tac >> fs[inst_wf_def] >>
     qpat_assum `!x y. (inst.inst_opcode = ADD \/ _) /\ _ ==> _` (qspecl_then [`x`,`y`] mp_tac) >> simp[]) >>
  `!k. k < LENGTH P1 ==> rel (EL k P1) (EL k P2) (EL k P3)` by fs[Abbr `rel`] >>
  mp_tac (Q.INST [`rel` |-> `rel`, `inst` |-> `inst`, `ps` |-> `ps`, `s` |-> `s`, `t` |-> `t`,
    `G1` |-> `G1`, `G2` |-> `G2`, `G3` |-> `G3`, `P1` |-> `P1`,
    `P2` |-> `P2`, `P3` |-> `P3`, `token` |-> `token`] cp_rel_next_prov) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  simp[Abbr `rel`]
QED

Theorem cp_source_affine[local]:
  cp_root36 D lo C form vs /\ ptr_chrono_history vs (all_at C form 36) h obs ==>
  !x y. (obs.po_inst.inst_opcode = ADD \/ obs.po_inst.inst_opcode = SUB) /\
    obs.po_inst.inst_operands = [x;y] ==> op_prov obs.po_prov x = NONE \/ op_prov obs.po_prov y = NONE
Proof
  strip_tac >> fs[cp_root36_def, o2_safe_cut_def] >>
  drule ptr_chrono_history_reachable >> simp[ptr_observation_reachable_def] >> strip_tac >>
  `EVERY (o2_ptr_ok P) (all_at C form 36).ctx_functions` by fs[EVERY_MEM] >>
  rpt strip_tac >>
  mp_tac (Q.INST [`C` |-> `all_at C form 36`, `vs` |-> `vs`,
    `stk` |-> `obs.po_stack`, `PG` |-> `obs.po_params`, `G` |-> `obs.po_prov`,
    `tn` |-> `obs.po_taint`, `fn` |-> `obs.po_fn`, `inst` |-> `obs.po_inst`,
    `s` |-> `obs.po_state`, `P` |-> `P`, `a` |-> `x`, `b` |-> `y`]
    o2PtrProvenanceTheory.o2_frame_affine_provenance_exclusions) >> simp[]
QED

Theorem cp_paired_fmp_floor[local]:
  ptr_paired_sample positions a at snapshot /\
  cp_stage rpolicy view C form g eom /\ cp_root36 D lo C form vs /\
  ptr_chrono_history vs (all_at C form 36) h a ==>
  eom <= w2n at.po_state.vs_fmp
Proof
  strip_tac >>
  `EVERY wf_function (all_at C form 36).ctx_functions` by
    fs[cp_stage_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule ptr_chrono_history_reachable >> simp[ptr_observation_reachable_def] >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `src_inv_of F o2_ptr_ok D (all_at C form 36) vs` by
    (simp[o2_safe_cut_whole] >> qexists_tac `lo` >> fs[cp_root36_def]) >>
  `raw_mem_ok (all_at C form 36) a.po_fn a.po_inst a.po_state` by
    (fs[o2PtrRowTheory.src_inv_of_def, mem_inv_raw_reachable] >> metis_tac[]) >>
  drule ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >> strip_tac >>
  PairCases_on `snapshot` >>
  `a.po_state.vs_fmp = at.po_state.vs_fmp` by
    (fs[ptr_paired_sample_def, concretizePtrRequestHistoryTheory.ptr_history_content_def,
        concretizePtrTaintContentTheory.ptr_taint_content_def,
        concretizePtrTaintContentTheory.ptr_taint_control_def,
        concretizePtrOpaqueRetpcTheory.ptr_core_shared_def,
        concretizePtrSharedFieldsTheory.ptr_shared_fields_def]) >>
  fs[cp_stage_def, cp_root36_def, fmp_variant_room_def, raw_mem_ok_def] >>
  res_tac >> decide_tac
QED

Theorem cp_bottom_next[local]:
  inst.inst_opcode <> ALLOCA /\
  step_inst fuel Ct inst u = OK s' /\ eom <= w2n u.vs_fmp /\
  (!v b sz. FLOOKUP G v = SOME (b,sz) /\ b < eom ==> MEM (SOME (b,sz)) PG) ==>
  !v b sz. FLOOKUP (step_prov PG G inst s') v = SOME (b,sz) /\ b < eom ==>
    MEM (SOME (b,sz)) PG
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (fs[step_prov_def] >> drule runtimeProvenanceSourcesTheory.set_prov_source >>
      strip_tac >- metis_tac[] >>
      drule lowerDloadPtrDallocaTheory.dalloca_step_success >> simp[] >> strip_tac >>
      fs[] >> gvs[out_prov_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE, set_prov_def] >> decide_tac) >>
  drule_all runtimeProvenanceSourcesTheory.step_prov_source >> strip_tac >>
  fs[] >> metis_tac[MEM_EL]
QED

Theorem cp_tagged_block_fields[local]:
  ptr_tagged_chrono_step C token a z PT TG saved PT' TG' saved' /\
  LENGTH a.po_stack = LENGTH z.po_stack /\ is_terminator a.po_inst.inst_opcode ==>
  PT' = PT /\ saved' = saved /\ TG' = entry_prov z.po_fn z.po_state TG
Proof
  simp[Once concretizePtrSourceOwnershipTheory.ptr_tagged_chrono_step_cases] >>
  rpt strip_tac >> gvs[ptr_observe_def, is_terminator_def] >>
  drule frameCfgBoundaryTheory.enters_block_control_labels >> simp[entry_prov_def]
QED

Theorem cp_entry_prov_labels[local]:
  enters_block fn s s1 ==> entry_prov fn s G = entry_prov fn s1 G
Proof
  strip_tac >> drule frameCfgBoundaryTheory.enters_block_control_labels >> simp[entry_prov_def]
QED

Theorem cp_block_maps[local]:
  ptr_paired_cursor lp z zt /\
  (!v. rel (FLOOKUP G1 v) (FLOOKUP G2 v) (FLOOKUP G3 v)) /\ rel NONE NONE NONE ==>
  !v. rel (FLOOKUP (entry_prov zt.po_fn zt.po_state G1) v)
          (FLOOKUP (entry_prov zt.po_fn zt.po_state G2) v)
          (FLOOKUP (entry_prov z.po_fn z.po_state G3) v)
Proof
  strip_tac >>
  fs[ptr_paired_cursor_def, concretizePtrPrefixLedgerTheory.ptr_ledger_block_alignment_def, entry_prov_def, cp_phis_prov_placed] >>
  drule_all cp_rel_phis_prov >> simp[]
QED

Theorem cp_bottom_entry[local]:
  (!v b sz. FLOOKUP G v = SOME (b,sz) /\ b < eom ==> MEM (SOME (b,sz)) PG) ==>
  !v b sz. FLOOKUP (entry_prov fn s G) v = SOME (b,sz) /\ b < eom ==> MEM (SOME (b,sz)) PG
Proof
  strip_tac >> rpt gen_tac >> simp[entry_prov_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >> strip_tac
  >- metis_tac[] >>
  drule runtimeProvenanceSourcesTheory.phis_prov_source >> strip_tac >- metis_tac[] >>
  Cases_on `op` >> gvs[op_prov_def] >> metis_tac[]
QED

Theorem cp_tagged_call_fields[local]:
  ptr_tagged_chrono_step C token a z PT TG saved PT' TG' saved' /\
  LENGTH z.po_stack = SUC (LENGTH a.po_stack) ==>
  ?nm ops. a.po_inst.inst_opcode = INVOKE /\ decode_invoke a.po_inst = SOME (nm,ops) /\
    PT' = MAP (op_prov TG) ops /\ TG' = FEMPTY /\ saved' = (PT,TG)::saved
Proof
  simp[Once concretizePtrSourceOwnershipTheory.ptr_tagged_chrono_step_cases] >>
  rpt strip_tac >> gvs[ptr_observe_def] >> metis_tac[]
QED

Theorem cp_tagged_ret_fields[local]:
  ptr_tagged_chrono_step C token a z PT TG saved PT' TG' saved' /\
  LENGTH a.po_stack = SUC (LENGTH z.po_stack) ==>
  ?f as_ RPT RTG tail. a.po_stack = f::as_ /\ saved = (RPT,RTG)::tail /\
    PT' = RPT /\ TG' = DRESTRICT RTG (COMPL (set f.cf_inst.inst_outputs)) /\ saved' = tail
Proof
  simp[Once concretizePtrSourceOwnershipTheory.ptr_tagged_chrono_step_cases] >>
  rpt strip_tac >> gvs[ptr_observe_def] >> metis_tac[]
QED

Theorem cp_front_extend[local]:
  h <> [] /\ EXISTS P (FRONT h) ==> EXISTS P (FRONT (h ++ [x]))
Proof
  simp[rich_listTheory.FRONT_APPEND] >> strip_tac >>
  qpat_assum `h <> []` (mp_tac o MATCH_MP APPEND_FRONT_LAST) >>
  disch_then (fn th => CONV_TAC (RAND_CONV (REWR_CONV (GSYM th)))) >>
  simp[EXISTS_APPEND]
QED

Theorem cp_window_extend[local]:
  ptr_chrono_history vs Ct ht at /\ ptr_chrono_step Ct at zt /\
  EVERY fn_inst_wf C.ctx_functions /\ EVERY (\g. ALL_DISTINCT (fn_labels g)) Ct.ctx_functions /\
  lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\ i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j ==>
  ?bb i j. lookup_block zt.po_state.vs_current_bb zt.po_fn.fn_blocks = SOME bb /\
    revert_forward_pair bb i j /\ i < zt.po_state.vs_inst_idx /\ zt.po_state.vs_inst_idx <= j
Proof
  strip_tac >> irule gasFocusConcretizeForwardWindowTheory.ptr_focus_forward_window_successor >>
  rpt (goal_assum (drule_at Any)) >>
  metis_tac[]
QED

Theorem cp_decode_extend[local]:
  ptr_chrono_history vs Ct ht at /\ ptr_chrono_step Ct at zt /\
  EVERY (\g. ALL_DISTINCT (fn_labels g)) Ct.ctx_functions /\
  EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT ht) ==>
  ?bb. lookup_block zt.po_state.vs_current_bb zt.po_fn.fn_blocks = SOME bb /\
    pure_decode_run (DROP zt.po_state.vs_inst_idx bb.bb_instructions) zt.po_state /\
    EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT (ht ++ [zt]))
Proof
  strip_tac >>
  `ptr_chrono_history vs Ct (ht ++ [zt]) zt` by metis_tac[ptr_chrono_history_rules] >>
  `EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT (ht ++ [zt]))` by
    (irule cp_front_extend >> simp[] >> metis_tac[ptr_chrono_history_end]) >>
  simp[] >> mp_tac (Q.SPECL [`vs`,`Ct`,`ht ++ [zt]`,`zt`]
    concretizeDecodeSuffixTheory.ptr_chrono_decode_front) >> simp[]
QED

Theorem cp_prefix_geometry[local]:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws ==>
  ptr_chrono_history vs C h a /\ ptr_chrono_history vs Ct ht at /\
  ptr_source_ownership vs C h a tokens registry births PT TG saved /\
  LENGTH h = LENGTH ht /\ LENGTH H = LENGTH h /\ h <> [] /\ ht <> [] /\
  LAST h = a /\ LAST ht = at /\
  EL (LENGTH ht - 1) H = (tokens,registry,births,PT,TG,saved,entries) /\
  LENGTH a.po_stack = LENGTH at.po_stack /\
  LENGTH tokens = SUC (LENGTH at.po_stack) /\ ALL_DISTINCT tokens /\
  LENGTH saved = LENGTH at.po_stack /\ done = COUNT_LIST (LENGTH h - 1)
Proof
  strip_tac >> drule ptr_paired_prefix_transcript >> strip_tac >>
  drule concretizePtrStructuralTranscriptTheory.ptr_structural_transcript_endpoint >> strip_tac >>
  drule concretizePtrStructuralTranscriptTheory.ptr_structural_transcript_erasure >> strip_tac >>
  drule concretizePtrStructuralTraceTheory.ptr_structural_trace_source >> strip_tac >>
  qpat_assum `ptr_structural_trace R vs C Ct h a ht at done _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP concretizePtrStructuralTraceTheory.ptr_structural_trace_target) >> strip_tac >>
  drule concretizePtrStructuralTraceTheory.ptr_structural_trace_ownership >> strip_tac >>
  drule concretizePtrStructuralTraceTheory.ptr_structural_trace_depth >> strip_tac >>
  drule concretizePtrStructuralTraceTheory.ptr_structural_trace_departures >> strip_tac >>
  drule concretizePtrStructuralTraceTheory.ptr_structural_trace_embedding >> strip_tac >>
  qpat_assum `ptr_chrono_history vs C h a` (mp_tac o MATCH_MP ptr_chrono_history_end) >> strip_tac >>
  qpat_assum `ptr_chrono_history vs Ct ht at` (mp_tac o MATCH_MP ptr_chrono_history_end) >>
  strip_tac >>
  drule concretizePtrSourceOwnershipTheory.ptr_source_ownership_stack_length >> strip_tac >>
  drule concretizePtrSourceOwnershipTheory.ptr_source_ownership_caches >> strip_tac >>
  drule concretizePtrActivationBirthsTheory.ptr_source_birth_caches_activations >> strip_tac >>
  drule concretizePtrActivationChronologyTheory.ptr_source_activations_distinct >> strip_tac >>
  `LENGTH h = LENGTH ht` by (gvs[rich_listTheory.LENGTH_COUNT_LIST] >> decide_tac) >>
  `H <> []` by (Cases_on `H` >> gvs[]) >>
  gvs[LAST_EL, arithmeticTheory.PRE_SUB1]
QED

Theorem cp_paired_append_snapshot[local]:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  ptr_paired_prefix R lp positions lo vs C Ct
    (h ++ delta) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
    tokens' registry' births' PT' TG' saved' entries'
    (H ++ snapshots) calls' ws' ==>
  delta = [z] /\ LENGTH snapshots = 1 /\
  concretizePtrStructuralTranscript$ptr_snapshot_step C h a z
    (tokens,registry,births,PT,TG,saved,entries)
    (tokens',registry',births',PT',TG',saved',entries')
Proof
  strip_tac >> qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ h a _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP cp_prefix_geometry) >> strip_tac >>
  qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ (h ++ delta) _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP cp_prefix_geometry) >> strip_tac >>
  `LENGTH delta = 1 /\ LENGTH snapshots = 1` by (fs[] >> decide_tac) >>
  `delta = [z]` by (Cases_on `delta` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  simp[] >> qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ (h ++ delta) _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP ptr_paired_prefix_transcript) >>
  drule concretizePtrStructuralTranscriptTheory.ptr_structural_transcript_adjacent >>
  disch_then (qspec_then `LENGTH h - 1` mp_tac) >>
  `SUC (LENGTH h - 1) = LENGTH h` by (Cases_on `h` >> gvs[]) >>
  `LENGTH h - 1 < LENGTH h` by (Cases_on `h` >> gvs[]) >>
  simp[EL_APPEND_EQN, rich_listTheory.TAKE_APPEND, GSYM LAST_EL] >>
  `LENGTH h - 1 < LENGTH H` by decide_tac >>
  `LENGTH (h ++ delta) - 1 = LENGTH h` by simp[] >>
  `TAKE (LENGTH ht) h = h` by metis_tac[TAKE_LENGTH_ID] >>
  `EL (LENGTH ht - 1) h = LAST h` by
    (qpat_assum `h <> []` (assume_tac o MATCH_MP (SPEC_ALL LAST_EL)) >>
     gvs[arithmeticTheory.PRE_SUB1]) >>
  `HD snapshots = (tokens',registry',births',PT',TG',saved',entries')` by
    (Cases_on `snapshots` >> gvs[EL_APPEND_EQN]) >>
  qpat_assum `TAKE (LENGTH ht) h = h` (fn th => PURE_REWRITE_TAC[th]) >>
  gvs[]
QED

Theorem cp_paired_saved_invoke[local]:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  k < LENGTH at.po_stack ==>
  (EL k a.po_stack).cf_inst = (EL k at.po_stack).cf_inst
Proof
  strip_tac >> drule ptr_paired_prefix_callers >> strip_tac >>
  fs[ptr_paired_callers_def] >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[] >>
  Cases_on `EL k calls` >> simp[ptr_paired_call_def, ptr_paired_frame_def] >>
  strip_tac >> drule cp_prefix_geometry >> strip_tac >>
  rename1 `j < LENGTH done` >>
  `j < LENGTH ht` by (gvs[rich_listTheory.LENGTH_COUNT_LIST] >> decide_tac) >>
  drule_all ptr_paired_prefix_alignment >> strip_tac >>
  gvs[EL_APPEND_EQN, rich_listTheory.LENGTH_COUNT_LIST] >> drule ptr_paired_cursor_image >> strip_tac >>
  gvs[concretizeMemLocDefsTheory.concretize_inst_with_positions_def]
QED

Theorem cp_entry_pair_params[local]:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  at.po_state.vs_inst_idx = 0 /\ at.po_state.vs_prev_bb = NONE ==>
  LENGTH PT = LENGTH at.po_params /\
  (!token aid. MEM (SOME (token,aid)) PT ==> MEM token (TL tokens))
Proof
  strip_tac >> drule ptr_paired_prefix_transcript >> strip_tac >>
  qpat_x_assum `ptr_structural_transcript _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once concretizePtrStructuralTranscriptTheory.ptr_structural_transcript_cases] >>
  strip_tac >> gvs[]
  >- (qpat_x_assum `ptr_chrono_history vs Ct [at] at` mp_tac >>
      simp[Once ptr_chrono_history_cases] >> strip_tac >> gvs[ptr_observe_def] >>
      metis_tac[ptr_chrono_history_end]) >>
  rename1 `ptr_chrono_step Ct atp at` >>
  rename1 `ptr_structural_transcript R vs C Ct hp ap htp atp _ _ _ _ _ _ _ _ _` >>
  drule concretizePtrStructuralTranscriptTheory.ptr_structural_transcript_erasure >> strip_tac >>
  drule concretizePtrStructuralTraceTheory.ptr_structural_trace_target >> strip_tac >>
  `htp <> []` by metis_tac[ptr_chrono_history_end] >>
  `LENGTH at.po_stack = SUC (LENGTH atp.po_stack)` by
    (`ptr_chrono_history vs Ct (htp ++ [at]) at` by metis_tac[ptr_chrono_history_rules] >>
     mp_tac (Q.SPECL [`vs`,`Ct`,`htp ++ [at]`,`at`] cp_entry_sample_root_or_call) >>
     simp[APPEND_EQ_SING, APPEND_11] >> strip_tac >> gvs[] >>
     rpt strip_tac >> `b = atp` by metis_tac[ptr_chrono_history_end] >>
     qpat_x_assum `b = atp` SUBST_ALL_TAC >> decide_tac)
  >| [decide_tac, ALL_TAC, decide_tac] >>
  drule concretizePtrStructuralTraceTheory.ptr_structural_trace_ownership >> strip_tac >>
  qpat_x_assum `ptr_tagged_chrono_step C _ ap a _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `ptr_chrono_step Ct atp at` mp_tac >>
  simp[Once ptr_chrono_step_cases, Once concretizePtrSourceOwnershipTheory.ptr_tagged_chrono_step_cases] >>
  rpt strip_tac >> gvs[ptr_observe_def, concretizePtrActivationChronologyTheory.ptr_activation_tokens_def] >>
  drule (Q.INST [`k` |-> `0`] cp_paired_saved_invoke) >> simp[ptr_observe_def] >> strip_tac >>
  gvs[MEM_MAP] >> rpt strip_tac >> Cases_on `y` >> gvs[op_prov_def] >>
  metis_tac[concretizePtrSourceOwnershipTheory.ptr_source_ownership_live_prov]
QED

Theorem cp_restart_fixed_ind[local]:
  (!lbl inst s1. fn_entry_label fn0 = SOME lbl /\
    enters_block fn0
      (s0 with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) s1 /\
    active_inst fn0 inst s1 ==> P [] PG0 FEMPTY entry_taint fn0 inst s1) /\
  (!stk PG G tn fn inst inst' s s' fuel.
    P stk PG G tn fn inst s /\ active_inst fn inst s /\
    ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
    step_inst fuel ctx inst s = OK s' /\
    active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
    P stk PG (step_prov PG G inst s') (mode_step_taint F inst s s' tn) fn inst'
      (s' with vs_inst_idx := SUC s.vs_inst_idx)) /\
  (!stk PG G tn fn inst inst' s s' s1 fuel.
    P stk PG G tn fn inst s /\ active_inst fn inst s /\
    is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK s' /\
    ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
    P stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn inst' s1) /\
  (!stk PG G tn caller inv s nm ops callee args cs s1 inst.
    P stk PG G tn caller inv s /\ active_inst caller inv s /\
    inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm,ops) /\
    lookup_function nm ctx.ctx_functions = SOME callee /\
    eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
    enters_block callee cs s1 /\ active_inst callee inst s1 ==>
    P (<| cf_fn := caller; cf_inst := inv; cf_state := s;
          cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
      (MAP (op_prov G) ops) FEMPTY (callee_entry_taint F G tn callee inv) callee inst s1) /\
  (!f stk PG G tn fn rinst s ret s_end s' inst' fuel.
    P (f::stk) PG G tn fn rinst s /\ active_inst fn rinst s /\
    step_inst fuel ctx rinst s = IntRet ret s_end /\
    bind_outputs f.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s' /\
    active_inst f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
    P stk f.cf_params (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)) ==>
  !stk PG G tn fn inst u.
    frame_reachable_from F fn0 [] PG0 FEMPTY entry_taint s0 ctx stk PG G tn fn inst u ==>
    P stk PG G tn fn inst u
Proof
  strip_tac >>
  `!f0 fs ps m t v X stk PG G tn fn inst u.
    frame_reachable_from F f0 fs ps m t v X stk PG G tn fn inst u ==>
    f0 = fn0 /\ fs = [] /\ ps = PG0 /\ m = FEMPTY /\ t = entry_taint /\ v = s0 /\ X = ctx ==>
    P stk PG G tn fn inst u` suffices_by metis_tac[] >>
  ho_match_mp_tac (Q.SPEC `F` frame_reachable_from_ind) >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >> metis_tac[]
QED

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
  rpt gen_tac >> strip_tac >>
  `EVERY (\f. first_block_no_phi f /\ fn_inst_wf f /\
     EVERY bb_well_formed f.fn_blocks /\
     (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
       IS_SOME (FLOOKUP (lp f) (Allocation i.inst_id)))) (all_at C form 36).ctx_functions` by
    (fs[cp_stage_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\f. ALL_DISTINCT (fn_labels f)) (all_at C form 37).ctx_functions` by
    (fs[cp_stage_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  `(all_at C form 36).ctx_entry = (all_at C form 37).ctx_entry` by simp[all_at_def] >>
  `vs0.vs_vars = FEMPTY` by fs[cp_root36_def, o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `EVERY fn_inst_wf (all_at C form 36).ctx_functions` by (fs[EVERY_MEM] >> metis_tac[]) >>
  ho_match_mp_tac cp_restart_fixed_ind >> rpt conj_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS)
  >- (`wf_function (form 37 g) /\ first_block_no_phi (form 37 g)` by
       (fs[cp_stage_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, all_at_def, ctx_fn_names_def,
           EVERY_MAP, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
      `s.vs_prev_bb = NONE /\ s.vs_inst_idx = 0 /\ s.vs_current_bb = lbl` by fs[fn_entry_state_def] >>
      `lookup_block lbl (form 37 g).fn_blocks = SOME (HD (form 37 g).fn_blocks)` by
        (Cases_on `(form 37 g).fn_blocks` >>
         gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm]) >>
      `u = s` by
        (qpat_x_assum `enters_block _ _ u` mp_tac >> simp[venom_state_component_equality] >>
         `s with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |> = s` by
           simp[venom_state_component_equality] >>
         fs[first_block_no_phi_def, makeSsaCurrentLockstepTheory.enters_block_no_phi]) >>
      `ptr_chrono_history vs0 (all_at C form 37) ht0 (ptr_observe stk PG G tn (form 37 g) ei s)` by
        metis_tac[cp_prefix_geometry] >>
      `active_inst (form 37 g) ei s` by
        (drule ptr_chrono_history_reachable >> simp[ptr_observation_reachable_def, ptr_observe_def] >>
         metis_tac[o1LowerDloadGhostTheory.frame_reachable_active_inst]) >>
      `inst = ei` by metis_tac[fmpStageBlockSimCodeTheory.active_inst_unique, wf_function_def] >>
      qpat_x_assum `u = s` SUBST_ALL_TAC >> qpat_x_assum `inst = ei` SUBST_ALL_TAC >>
      `G = FEMPTY` by
        (qpat_assum `ptr_chrono_history vs0 (all_at C form 37) ht0 _`
           (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] (SPEC_ALL cp_entry_sample_root_or_call))) >>
         simp[ptr_observe_def]) >>
      drule_then (map_every assume_tac o CONJUNCTS) cp_prefix_geometry >>
      drule ptr_paired_prefix_endpoint >> strip_tac >>
      drule_then (map_every assume_tac o CONJUNCTS) ptr_paired_cursor_image >>
      drule_all ptr_paired_prefix_source_while >> strip_tac >>
      `a0.po_state.vs_inst_idx = 0 /\ a0.po_state.vs_prev_bb = NONE` by
        fs[ptr_paired_cursor_def, ptr_observe_def] >>
      `a0.po_prov = FEMPTY` by
        (mp_tac (Q.SPECL [`vs0`,`all_at C form 36`,`h0`,`a0`] cp_entry_sample_root_or_call) >> simp[]) >>
      `LENGTH PT_e = LENGTH PG /\ !tok aid. MEM (SOME (tok,aid)) PT_e ==> MEM tok (TL tokens_e)` by
        (drule cp_entry_pair_params >> simp[ptr_observe_def] >> metis_tac[]) >>
      `(!k. k < LENGTH PG /\ IS_SOME (EL k PG) ==> EL k PT_e = NONE) /\
        (!v. IS_SOME (FLOOKUP TG_e v) \/ IS_SOME (FLOOKUP G v) ==>
             IS_SOME (FLOOKUP a0.po_prov v))` by
        (drule_all cp_pairing_record_support >>
         qpat_assum `ptr_source_ownership vs0 (all_at C form 36) h0 a0 tokens_e registry_e births_e PT_e TG_e saved_e`
           (mp_tac o CONJUNCT1 o MATCH_MP (SPEC_ALL ptr_source_ownership_tag_support)) >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[ptr_observe_def] >> metis_tac[IS_SOME_EXISTS]) >>
      pop_assum strip_assume_tac >>
      `cp_record_relation positions (TL tokens_e) [] PG0 FEMPTY
        (ptr_observe stk PG G tn (form 37 g) ei s)
        (tokens_e,registry_e,births_e,PT_e,TG_e,saved_e,entries_e)` by
        (fs[cp_record_relation_def, ptr_observe_def] >> rpt conj_tac
         >- (rpt strip_tac >>
             `!tok aid. EL k PT_e = SOME (tok,aid) ==> MEM tok (TL tokens_e)` by
               (rpt strip_tac >> `k < LENGTH PT_e` by decide_tac >> metis_tac[MEM_EL]) >>
             Cases_on `EL k PG` >> Cases_on `EL k PT_e` >> gvs[AllCaseEqs()] >> metis_tac[]) >>
         rpt strip_tac >>
         qpat_x_assum `!v. IS_SOME (FLOOKUP TG_e v) \/ _ ==> _` (qspec_then `v` mp_tac) >> simp[]) >>
      qexists_tac `[]` >> simp[] >>
      goal_assum (drule_at Any) >>
      fs[ptr_observe_def] >> disj1_tac >>
      goal_assum (drule_at Any) >> qexistsl_tac [`h0`,`COUNT_LIST (LENGTH ht0 - 1)`,`registry_e`,`births_e`,`PT_e`,`TG_e`,`saved_e`,`entries_e`,`H0`,`calls0`,`ws0`] >> simp[] >> gvs[]) >>
  qpat_x_assum `?ext at stk1'. _`
    (CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN (map_every assume_tac o CONJUNCTS)))) >>
  rename1 `ptr_chrono_history vs0 (all_at C form 37) (ht0 ++ ext) at` >>
  `at = ptr_observe at.po_stack at.po_params at.po_prov at.po_taint at.po_fn at.po_inst at.po_state` by
    (simp[ptr_observe_def, ptr_observation_component_equality])
  >| [(qabbrev_tac `zt = ptr_observe at.po_stack at.po_params (step_prov at.po_params at.po_prov inst s')
         (step_taint inst u s' at.po_taint) fn inst' (s' with vs_inst_idx := SUC u.vs_inst_idx)` >>
      `ptr_chrono_step (all_at C form 37) at zt` by
        (qunabbrev_tac `zt` >> qpat_assum `at = ptr_observe _ _ _ _ _ _ _`
           (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
         qpat_assum `at.po_fn = fn` (fn th => PURE_REWRITE_TAC[th]) >>
         qpat_assum `at.po_inst = inst` (fn th => PURE_REWRITE_TAC[th]) >>
         qpat_assum `at.po_state = u` (fn th => PURE_REWRITE_TAC[th]) >>
         irule (CONJUNCT1 ptr_chrono_step_rules) >> simp[] >> metis_tac[]) >>
      qabbrev_tac `stkT = stk1'`),
   (rename1 `enters_block fn s' s1` >>
    qabbrev_tac `zt = ptr_observe at.po_stack at.po_params (entry_prov fn s' at.po_prov)
       (entry_taint_vars fn s' at.po_taint) fn inst' s1` >>
    `ptr_chrono_step (all_at C form 37) at zt` by
      (qunabbrev_tac `zt` >> qpat_assum `at = ptr_observe _ _ _ _ _ _ _`
         (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
       qpat_assum `at.po_fn = fn` (fn th => PURE_REWRITE_TAC[th]) >>
       qpat_assum `at.po_inst = inst` (fn th => PURE_REWRITE_TAC[th]) >>
       qpat_assum `at.po_state = u` (fn th => PURE_REWRITE_TAC[th]) >>
       irule (List.nth (CONJUNCTS ptr_chrono_step_rules,1)) >>
       rpt conj_tac >> simp[] >> goal_assum (drule_at Any)) >>
    qabbrev_tac `stkT = stk1'`),
   (qabbrev_tac `ft = <| cf_fn := fn; cf_inst := inst; cf_state := u;
         cf_params := at.po_params; cf_prov := at.po_prov; cf_tvar := at.po_taint.t_var |>` >>
    qabbrev_tac `zt = ptr_observe (ft::at.po_stack) (MAP (op_prov at.po_prov) ops) FEMPTY
       (at.po_taint with t_var := FEMPTY) fn' inst' u'` >>
    `ptr_chrono_step (all_at C form 37) at zt` by
      (qunabbrev_tac `zt` >> qunabbrev_tac `ft` >>
       qpat_assum `at = ptr_observe _ _ _ _ _ _ _`
         (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
       qpat_assum `at.po_fn = fn` (fn th => PURE_REWRITE_TAC[th]) >>
       qpat_assum `at.po_inst = inst` (fn th => PURE_REWRITE_TAC[th]) >>
       qpat_assum `at.po_state = u` (fn th => PURE_REWRITE_TAC[th]) >>
       irule (List.nth (CONJUNCTS ptr_chrono_step_rules,2)) >> simp[] >> metis_tac[]) >>
    qabbrev_tac `stkT = ft::stk1'`),
   (qpat_x_assum `LIST_REL _ stk1' (f::stk1)` mp_tac >>
    simp[LIST_REL_CONS2] >> strip_tac >>
    rename1 `stk1' = ft::stkt` >>
    `at.po_stack = ft::(stkt ++ stk)` by fs[] >>
    qabbrev_tac `zt = ptr_observe (stkt ++ stk) ft.cf_params
      (DRESTRICT ft.cf_prov (COMPL (set ft.cf_inst.inst_outputs)))
      (at.po_taint with t_var := DRESTRICT ft.cf_tvar (COMPL (set ft.cf_inst.inst_outputs)))
      f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` >>
    `ptr_chrono_step (all_at C form 37) at zt` by
      (qunabbrev_tac `zt` >> qpat_assum `at = ptr_observe _ _ _ _ _ _ _`
         (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
       qpat_assum `at.po_stack = ft::(stkt ++ stk)` (fn th => PURE_REWRITE_TAC[th]) >>
       simp[] >>
       qpat_assum `ft.cf_fn = f.cf_fn` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
       qpat_assum `ft.cf_inst = f.cf_inst` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
       qpat_assum `ft.cf_state = f.cf_state` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
       irule (List.nth (CONJUNCTS ptr_chrono_step_rules,3)) >> simp[] >> metis_tac[]) >>
    qabbrev_tac `stkT = stkt`)] >>
  (qexistsl_tac [`ext ++ [zt]`,`zt`,`stkT`] >>
  rpt conj_tac
  >| [ (once_rewrite_tac[APPEND_ASSOC] >> irule (CONJUNCT2 ptr_chrono_history_rules) >> metis_tac[]),
       simp[Abbr `zt`, ptr_observe_def], simp[Abbr `zt`, ptr_observe_def],
       simp[Abbr `zt`, ptr_observe_def], simp[Abbr `zt`, Abbr `stkT`, ptr_observe_def],
       (simp[Abbr `stkT`] >> simp[Abbr `ft`]), ALL_TAC]) >>
  (qpat_x_assum `(?h a done tokens registry births PT TG saved entries H calls ws pre Gb. _) \/ _`
    strip_assume_tac)
  >> qpat_x_assum `at = ptr_observe _ _ _ _ _ _ _` (K ALL_TAC) >>
  (FIRST [
    (qpat_assum `revert_forward_pair bb i j` (K ALL_TAC) >>
     disj2_tac >> disj1_tac >> drule_all cp_window_extend >> simp[]),
    (qpat_assum `EXISTS _ (FRONT (ht0 ++ ext))` (K ALL_TAC) >>
     disj2_tac >> disj2_tac >> once_rewrite_tac[APPEND_ASSOC] >>
     drule_all cp_decode_extend >> simp[]), ALL_TAC]) >>
  once_rewrite_tac[APPEND_ASSOC] >>
  mp_tac (Q.INST [`C` |-> `all_at C form 36`, `Ct` |-> `all_at C form 37`,
    `vs` |-> `vs0`, `ht` |-> `ht0 ++ ext`] cp_paired_coverage_step) >>
  (impl_tac >- (simp[] >> conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  (FIRST [
    (qpat_assum `revert_forward_pair bb i j` (K ALL_TAC) >>
     disj2_tac >> disj1_tac >> qexistsl_tac [`bb`,`i`,`j`] >> simp[]),
    (qpat_assum `EXISTS _ (FRONT ((ht0 ++ ext) ++ [zt]))` (K ALL_TAC) >>
     disj2_tac >> disj2_tac >> qexists_tac `bb` >> simp[]), ALL_TAC]) >>
  disj1_tac >>
  drule_all cp_paired_append_snapshot >> strip_tac >>
  qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ h a _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o MATCH_MP cp_prefix_geometry) >>
  qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ (h ++ delta) _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o MATCH_MP cp_prefix_geometry) >>
  `LENGTH ht0 - 1 < LENGTH H` by
    (fs[] >> `ht0 <> []` by metis_tac[cp_prefix_geometry] >> Cases_on `ht0` >> gvs[]) >>
  `EL (LENGTH ht0 - 1) (H ++ snapshots) =
     (tokens_e,registry_e,births_e,PT_e,TG_e,saved_e,entries_e)` by simp[EL_APPEND_EQN] >>
  qpat_assum `concretizePtrStructuralTranscript$ptr_snapshot_step _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [concretizePtrStructuralTranscriptTheory.ptr_snapshot_step_def]) >>
  qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ h a _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (SPEC_ALL ptr_paired_prefix_endpoint)) >>
  qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ (h ++ delta) _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (SPEC_ALL ptr_paired_prefix_endpoint)) >>
  simp[] >>
  qexistsl_tac [`h ++ delta`,`z`,`done ++ [LENGTH h - 1]`,`registry'`,`births'`,`PT'`,`TG'`,
    `saved'`,`entries'`,`H ++ snapshots`,`calls'`,`ws'`] >>
  `tokens_e <> []` by metis_tac[cp_prefix_geometry, LENGTH_NIL, DECIDE ``SUC n <> 0``] >>
  `~MEM (HD tokens) (TL tokens_e)` by
    (qpat_assum `tokens = pre ++ tokens_e` (fn eq =>
       qpat_assum `ALL_DISTINCT tokens` (mp_tac o REWRITE_RULE [eq]) >>
       PURE_REWRITE_TAC [eq]) >>
     Cases_on `pre` >> Cases_on `tokens_e` >>
     simp[ALL_DISTINCT_APPEND]) >>
  `LENGTH a.po_stack = LENGTH at.po_stack /\ LENGTH z.po_stack = LENGTH zt.po_stack` by simp[] >>
  `LENGTH at.po_stack = LENGTH stk1' + LENGTH stk` by simp[] >>
  `LENGTH zt.po_stack = LENGTH stkT + LENGTH stk` by simp[Abbr `zt`, Abbr `stkT`, ptr_observe_def]
    >| [qexists_tac `pre`, qexists_tac `pre`, qexists_tac `LENGTH h::pre`, qexists_tac `TL pre`] >>
  `LENGTH stk1' = LENGTH pre` by
    (qpat_assum `LENGTH pre = _` mp_tac >> simp[] >> metis_tac[LIST_REL_LENGTH]) >>
  `tokens' = ptr_activation_tokens h a z (pre ++ tokens_e)` by simp[] >>
  (FIRST [
    (qpat_assum `Abbrev (stkT = stk1')` (K ALL_TAC) >> `tokens' = pre ++ tokens_e` by
       simp[concretizePtrActivationChronologyTheory.ptr_activation_tokens_def, Abbr `stkT`]),
    (qpat_assum `Abbrev (stkT = ft::stk1')` (K ALL_TAC) >>
     `tokens' = (LENGTH h::pre) ++ tokens_e` by
       simp[concretizePtrActivationChronologyTheory.ptr_activation_tokens_def, Abbr `stkT`]),
    (`tokens' = TL pre ++ tokens_e` by
       (qpat_assum `stk1' = ft::stkT` mp_tac >> simp[concretizePtrActivationChronologyTheory.ptr_activation_tokens_def] >>
        Cases_on `pre` >> gvs[]))]) >>
  rpt (qpat_x_assum `tokens' = ptr_activation_tokens _ _ _ _` (K ALL_TAC)) >>
  qpat_x_assum `registry' = ptr_activation_registry _ _ _ _` (K ALL_TAC) >>
  qpat_x_assum `births' = ptr_birth_overlay _ _ _` (K ALL_TAC) >>
  qpat_x_assum `tokens' = _` SUBST_ALL_TAC >>
  qpat_x_assum `delta = [z]` SUBST_ALL_TAC >>
  asm_rewrite_tac[] >>
  qpat_assum `ptr_chrono_history vs0 (all_at C form 36) h a`
    (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] cp_source_inst_wf)) >> simp[] >> strip_tac >>
  `a.po_inst.inst_opcode = ALLOCA ==> IS_SOME (FLOOKUP (lp a.po_fn) (Allocation a.po_inst.inst_id))` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all cp_concrete_shape >> strip_tac
  >- (`LENGTH a.po_stack = LENGTH z.po_stack` by fs[Abbr `zt`, ptr_observe_def] >>
      `concretize_inst_with_positions (lp a.po_fn) a.po_inst = inst` by metis_tac[] >>
      `~is_terminator a.po_inst.inst_opcode` by
        (qpat_assum `is_terminator (concretize_inst_with_positions _ _).inst_opcode <=> _` mp_tac >>
         qpat_assum `concretize_inst_with_positions _ _ = inst` (fn th => REWRITE_TAC[th]) >> simp[]) >>
      drule_all cp_tagged_next_fields >> strip_tac >>
      `!v. IS_SOME (FLOOKUP TG v) \/ IS_SOME (FLOOKUP at.po_prov v) ==>
            IS_SOME (FLOOKUP a.po_prov v)` by
        (mp_tac (Q.SPECL [`rpolicy`,`view`,`C`,`form`,`g`,`D`,`lo`,`eom`,`vs0`,`R`,`lp`,`positions`,
          `h`,`a`,`ht0 ++ ext`,`at`,`done`,`tokens`,`registry`,`births`,`PT`,`TG`,`saved`,`entries`,`H`,`calls`,`ws`]
          cp_pairing_record_support) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         qpat_assum `ptr_source_ownership vs0 (all_at C form 36) h a tokens registry births PT TG saved`
           (mp_tac o CONJUNCT1 o MATCH_MP (SPEC_ALL ptr_source_ownership_tag_support)) >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[IS_SOME_EXISTS]) >>
      `!x y. (a.po_inst.inst_opcode = ADD \/ a.po_inst.inst_opcode = SUB) /\
        a.po_inst.inst_operands = [x;y] ==> op_prov a.po_prov x = NONE \/ op_prov a.po_prov y = NONE` by
        (mp_tac (Q.INST [`vs` |-> `vs0`, `h` |-> `h`, `obs` |-> `a`] cp_source_affine) >> simp[]) >>
      `cp_record_relation positions (TL tokens_e) stk1 PG1 (step_prov PG1 G1 inst s') zt
        (pre ++ tokens_e,registry',births',PT',TG',saved',entries')` by
        (qpat_assum `cp_record_relation positions _ stk1 PG1 G1 at _`
           (map_every assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) [cp_record_relation_def, LET_THM]) >>
         simp[cp_record_relation_def, Abbr `zt`, ptr_observe_def] >>
         mp_tac (Q.INST [`P1` |-> `PG1`, `P2` |-> `at.po_params`, `P3` |-> `PT`,
          `G1` |-> `G1`, `G2` |-> `at.po_prov`, `G3` |-> `TG`, `G0` |-> `a.po_prov`,
          `inst` |-> `a.po_inst`, `ps` |-> `lp a.po_fn`, `positions` |-> `positions`,
          `callers` |-> `TL tokens_e`, `token` |-> `HD tokens`, `s` |-> `s'`, `t` |-> `z.po_state`]
          cp_current_next) >> simp[] >>
         qpat_assum `at.po_inst = concretize_inst_with_positions _ _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
         simp[] >>
         impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
           (rpt strip_tac >> qpat_assum `!v. IS_SOME (FLOOKUP TG v) \/ _ ==> _` (qspec_then `v` mp_tac) >> simp[])]) >>
         simp[] >>
         qpat_assum `!k. k < LENGTH stk1 ==> _` mp_tac >>
         qpat_assum `at.po_stack = _` (fn th => PURE_REWRITE_TAC[th]) >> simp[]) >>
      `eom <= w2n u.vs_fmp` by
        (qpat_assum `at.po_state = u` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
         qpat_assum `ptr_paired_sample positions a at _` (fn th =>
           mp_tac (Q.INST [`C'` |-> `C`] (MATCH_MP
             (REWRITE_RULE [GSYM AND_IMP_INTRO] (Q.INST [`vs` |-> `vs0`, `C` |-> `C`,
               `rpolicy` |-> `rpolicy`, `view` |-> `view`, `form` |-> `form`,
               `g` |-> `g`, `eom` |-> `eom`, `D` |-> `D`, `lo` |-> `lo`, `h` |-> `h`]
               cp_paired_fmp_floor)) th))) >> simp[]) >>
      `inst.inst_opcode <> ALLOCA` by
        (qpat_assum `(concretize_inst_with_positions _ _).inst_opcode <> ALLOCA` mp_tac >>
         qpat_assum `concretize_inst_with_positions _ _ = inst` (fn th => REWRITE_TAC[th]) >> simp[]) >>
      Cases_on `stk1`
      >- (qexists_tac `step_prov PG1 G1 inst s'` >> conj_tac
          >- (qpat_x_assum `cp_record_relation positions _ [] PG1 (step_prov _ _ _ _) _ _` mp_tac >> asm_rewrite_tac[]) >>
          qpat_assum `LAST ((PG1,G1)::MAP _ []) = _` mp_tac >> simp[] >>
          strip_tac >>
          mp_tac (Q.INST [`inst` |-> `inst`, `Ct` |-> `all_at C form 37`,
            `fuel` |-> `fuel`, `u` |-> `u`, `s'` |-> `s'`, `PG` |-> `PG0`, `G` |-> `Gb`,
            `eom` |-> `eom`] cp_bottom_next) >> fs[] >>
          qpat_assum `!v b sz. FLOOKUP Gb v = SOME (b,sz) /\ _ ==> _` mp_tac >>
          disch_then (fn th => disch_then (fn th2 => ACCEPT_TAC (MP th2 th)))) >>
      qexists_tac `Gb` >> conj_tac
      >- (qpat_x_assum `cp_record_relation positions _ (_::_) PG1 (step_prov _ _ _ _) _ _` mp_tac >> asm_rewrite_tac[]) >>
      fs[] >> first_assum ACCEPT_TAC)
  >- (`LENGTH a.po_stack = LENGTH z.po_stack` by fs[Abbr `zt`, ptr_observe_def] >>
      `concretize_inst_with_positions (lp a.po_fn) a.po_inst = inst` by metis_tac[] >>
      `is_terminator a.po_inst.inst_opcode` by
        (qpat_assum `is_terminator (concretize_inst_with_positions _ _).inst_opcode <=> _` mp_tac >>
         qpat_assum `concretize_inst_with_positions _ _ = inst` (fn th => REWRITE_TAC[th]) >> simp[]) >>
      drule_all cp_tagged_block_fields >> strip_tac >>
      `!M. entry_prov zt.po_fn zt.po_state M = entry_prov fn s' M` by
        (simp[Abbr `zt`, ptr_observe_def] >> drule cp_entry_prov_labels >> simp[]) >>
      qpat_assum `cp_record_relation positions _ stk1 PG1 G1 at _`
        (map_every assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) [cp_record_relation_def, LET_THM]) >>
      `!v r. FLOOKUP (entry_prov fn s' G1) v = SOME r <=>
        FLOOKUP (entry_prov fn s' at.po_prov) v = SOME r \/
        ?tok aid. FLOOKUP TG' v = SOME (tok,aid) /\ MEM tok (TL tokens_e) /\
          FLOOKUP positions (Allocation aid) = SOME r` by
        (mp_tac (Q.INST [`rel` |-> `\rec tgt tag. !r. rec = SOME r <=> tgt = SOME r \/
            ?tok aid. tag = SOME (tok,aid) /\ MEM tok (TL tokens_e) /\
            FLOOKUP positions (Allocation aid) = SOME r`,
          `lp` |-> `lp`, `z` |-> `z`, `zt` |-> `zt`, `G1` |-> `G1`,
          `G2` |-> `at.po_prov`, `G3` |-> `TG`] cp_block_maps) >> simp[]) >>
      `cp_record_relation positions (TL tokens_e) stk1 PG1 (entry_prov fn s' G1) zt
        (pre ++ tokens_e,registry',births',PT',TG',saved',entries')` by
        (simp[cp_record_relation_def, Abbr `zt`, ptr_observe_def] >>
         qpat_assum `!v r. FLOOKUP (entry_prov fn s' G1) v = SOME r <=> _` mp_tac >> simp[] >>
         qpat_assum `!k. k < LENGTH stk1 ==> _` mp_tac >>
         qpat_assum `at.po_stack = _` (fn th => PURE_REWRITE_TAC[th]) >> simp[]) >>
      Cases_on `stk1`
      >- (qexists_tac `entry_prov fn s' G1` >> conj_tac
          >- (qpat_x_assum `cp_record_relation positions _ [] PG1 (entry_prov _ _ _) _ _` mp_tac >> asm_rewrite_tac[]) >>
          qpat_x_assum `!v r. FLOOKUP (entry_prov fn s' G1) v = SOME r <=> _` (K ALL_TAC) >>
          qpat_assum `LAST ((PG1,G1)::MAP _ []) = _` mp_tac >> simp[] >> strip_tac >>
          mp_tac (Q.INST [`fn` |-> `fn`, `s` |-> `s'`, `PG` |-> `PG0`, `G` |-> `Gb`,
            `eom` |-> `eom`] cp_bottom_entry) >> fs[] >>
          qpat_assum `!v b sz. FLOOKUP Gb v = SOME (b,sz) /\ _ ==> _` mp_tac >>
          disch_then (fn th => disch_then (fn th2 => ACCEPT_TAC (MP th2 th)))) >>
      qexists_tac `Gb` >> conj_tac
      >- (qpat_x_assum `cp_record_relation positions _ (_::_) PG1 (entry_prov _ _ _) _ _` mp_tac >> asm_rewrite_tac[]) >>
      fs[] >> first_assum ACCEPT_TAC)
  >- (`LENGTH z.po_stack = SUC (LENGTH a.po_stack)` by fs[Abbr `zt`, ptr_observe_def] >>
      drule_all cp_tagged_call_fields >> strip_tac >>
      `a.po_inst = inst` by
        (qpat_assum `at.po_inst = inst` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
         qpat_assum `at.po_inst = concretize_inst_with_positions _ _` (fn th => PURE_REWRITE_TAC[th]) >>
         simp[concretizeMemLocDefsTheory.concretize_inst_with_positions_def]) >>
      `PT' = MAP (op_prov TG) ops` by fs[] >>
      qpat_assum `cp_record_relation positions _ stk1 PG1 G1 at _`
        (map_every assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) [cp_record_relation_def, LET_THM]) >>
      `!op r. op_prov G1 op = SOME r <=>
        op_prov at.po_prov op = SOME r \/
        ?tok aid. op_prov TG op = SOME (tok,aid) /\ MEM tok (TL tokens_e) /\
          FLOOKUP positions (Allocation aid) = SOME r` by
        (Cases >> simp[op_prov_def]) >>
      simp[cp_record_relation_def, Abbr `zt`, Abbr `ft`, ptr_observe_def, EL_MAP] >>
      Cases >> simp[] >>
      qpat_assum `!k. k < LENGTH stk1 ==> _` mp_tac >>
      qpat_assum `at.po_stack = _` (fn th => PURE_REWRITE_TAC[th]) >> simp[]) >>
  `LENGTH stkT = LENGTH stk1` by metis_tac[LIST_REL_LENGTH] >>
  `LENGTH a.po_stack = SUC (LENGTH z.po_stack)` by fs[Abbr `zt`, ptr_observe_def] >>
  drule_all cp_tagged_ret_fields >> strip_tac >>
  rename1 `a.po_stack = fa::astk` >>
  `fa.cf_inst = ft.cf_inst` by
    (qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ h a _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
          (Q.INST [`k` |-> `0`] cp_paired_saved_invoke))) >> simp[]) >>
  qpat_assum `cp_record_relation positions _ (f::stk1) PG1 G1 at _`
    (map_every assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) [cp_record_relation_def, LET_THM]) >>
  qpat_assum `!k. k < SUC (LENGTH stk1) ==> _` (qspec_then `0` (fn th =>
    qpat_assum `at.po_stack = ft::_` (fn st =>
      qpat_assum `saved = _::_` (fn sv =>
        map_every assume_tac (CONJUNCTS (SIMP_RULE (srw_ss()) [st,sv] th)))))) >>
  `cp_record_relation positions (TL tokens_e) stk1 f.cf_params
    (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs))) zt
    (TL pre ++ tokens_e,registry',births',PT',TG',saved',entries')` by
    (simp[cp_record_relation_def, Abbr `zt`, ptr_observe_def] >>
     rpt conj_tac
     >- (gen_tac >> Cases_on `v IN set f.cf_inst.inst_outputs` >> simp[FLOOKUP_DRESTRICT]) >>
     gen_tac >>
     qpat_assum `!k. k < SUC (LENGTH stk1) ==> _` (qspec_then `SUC k` (fn th =>
       qpat_assum `at.po_stack = ft::_` (fn st =>
         qpat_assum `saved = _::_` (fn sv =>
           ACCEPT_TAC (SIMP_RULE (srw_ss()) [st,sv] th)))))) >>
  Cases_on `stk1`
  >- (qexists_tac `DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs))` >>
      fs[] >> rpt strip_tac >> Cases_on `v IN set f.cf_inst.inst_outputs` >> fs[FLOOKUP_DRESTRICT] >>
      qpat_assum `!v b sz. FLOOKUP Gb v = SOME (b,sz) /\ _ ==> _`
        (qspecl_then [`v`,`b`,`sz`] mp_tac) >> simp[]) >>
  qexists_tac `Gb` >> fs[] >> first_assum ACCEPT_TAC
QED

(* ===== The placing header ===== *)

(* The view is the O2 walk view of cml_cut_stage.  The paired prefix is the
   one at the entry itself, with the two guards of the first outcome of
   ptr_paired_history_coverage_safe; its last snapshot is the entry's, and PG0
   is read off it as in cp_restart_paired_history above.  After it come the
   premises of ptr_paired_history_coverage_safe with no giver at the O2
   rules. *)
Theorem cp_paired_access_ranges[local]:
  cp_stage rpolicy view C form g eom /\
  cp_root36 D lo C form vs0 /\
  ptr_paired_prefix R lp positions lo vs0
    (all_at C form 36) (all_at C form 37)
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  ptr_stage_placements (all_at C form 37) positions /\
  ~in_revert_forward a.po_fn a.po_state /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 (all_at C form 36) a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
  ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  at.po_inst = a.po_inst /\
  ((mops = mem_read_ops a.po_inst /\
    rs = source_memory_read_ranges a.po_inst a.po_state /\
    rt = source_memory_read_ranges at.po_inst at.po_state) \/
   (mops = mem_write_ops a.po_inst /\
    rs = source_memory_write_ranges a.po_inst a.po_state /\
    rt = source_memory_write_ranges at.po_inst at.po_state)) /\
  MEM (off,len) rt /\ 0 < len ==>
  ?off_s. MEM (off_s,len) rs /\
    ((off = off_s /\ off_s + len <= lo /\
       (!ops. mops = SOME ops ==> op_prov a.po_prov ops.iao_ofst = NONE /\
                                  op_prov TG ops.iao_ofst = NONE)) \/
     (?ops x y. mops = SOME ops /\
       eval_operand ops.iao_ofst a.po_state = SOME x /\
       eval_operand ops.iao_ofst at.po_state = SOME y /\
       off_s = w2n x /\ off = w2n y /\
       ptr_lookup_transport births positions (op_prov TG ops.iao_ofst) {}
         (SOME x) (SOME y) /\
       ((x = y /\ op_prov TG ops.iao_ofst = NONE /\
           (w2n x + len <= lo \/ dyn_floor (all_at C form 36) vs0 <= w2n x)) \/
        (?v token aid b sz pa d owner output.
          ops.iao_ofst = Var v /\ FLOOKUP TG v = SOME (token,aid) /\
          FLOOKUP a.po_prov v = SOME (b,sz) /\
          EL (LENGTH h - 1) H = (tokens,registry,births,PT,TG,saved,entries) /\
          d <= LENGTH a.po_stack /\ EL (LENGTH a.po_stack - d) tokens = token /\
          FLOOKUP registry token = SOME owner /\ owner = (ptr_owner_view d a).cf_fn /\
          FLOOKUP (ptr_owner_view d a).cf_state.vs_allocas aid = SOME (b,sz) /\
          lookup_function owner.fn_name (all_at C form 37).ctx_functions = SOME output /\
          MEM (Allocation aid,pa,sz) output.fn_mems_used /\
          FLOOKUP births (token,aid) = SOME (b,sz) /\
          FLOOKUP positions (Allocation aid) = SOME (pa,sz) /\
          b <= w2n x /\ w2n x + len <= b + sz /\
          w2n y = pa + (w2n x - b) /\ pa + sz <= eom /\ w2n y + len <= eom))))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  fs[cp_stage_def, cp_root36_def, o2_safe_cut_def, o1PassContractTheory.o1_run_state_ok_def] >>
  qabbrev_tac `Xs = all_at C form 36` >> qabbrev_tac `Xt = all_at C form 37` >>
  `ptr_discipline_upto_of F fn_concretize_ptr_ok lo
      (SUC (LENGTH vs0.vs_gas_readings)) Xs vs0` by
    (fs[ptr_run_where_def, o1SafeUptoOfTheory.ptr_discipline_upto_of_def] >>
     conj_tac >-
       (qexists_tac `P` >> fs[listTheory.EVERY_MEM] >>
        metis_tac[o2_ptr_ok_concretize_clause]) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`C` |-> `Xs`, `C'` |-> `Xt`, `vs` |-> `vs0`,
    `n` |-> `SUC (LENGTH vs0.vs_gas_readings)`]
    (SPEC_ALL gasFocusConcretizeCutCoverageTheory.focus_cut_paired_access_ranges)) >>
  fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components]
QED

Theorem cp_own_restart_function[local]:
  !stk PG G tn fn inst u.
    frame_reachable_from F fn0 [] PG0 FEMPTY entry_taint s0 ctx stk PG G tn fn inst u ==>
    (if stk = [] then fn else (LAST stk).cf_fn) = fn0
Proof
  ho_match_mp_tac cp_restart_fixed_ind >> simp[] >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> Cases_on `stk` >> gvs[]
QED

Theorem cp_write_opcode_exclusions[local]:
  mem_write_ops inst = SOME wo ==>
  ~MEM inst.inst_opcode [ASSIGN; REVERT; NOP; ASSERT; MLOAD; ILOAD; SHA3] /\
  ~pure_decode_opcode inst.inst_opcode
Proof
  Cases_on `inst.inst_opcode` >>
  simp[memLocDefsTheory.mem_write_ops_def, pure_decode_opcode_def,
       decodeAbortDefsTheory.operand_only_opcode_def]
QED

Theorem cp_placing_dyn_floor[local]:
  !C C' s eom. fmp_variant_room NONE C' s /\ max_live_eom C' = SOME eom ==>
    eom <= dyn_floor C s
Proof
  simp[fmp_variant_room_def, dyn_floor_def] >> rpt strip_tac >>
  `eom <= w2n s.vs_initial_fmp` by metis_tac[] >>
  `w2n s.vs_initial_fmp < dimword (:256)` by irule wordsTheory.w2n_lt >>
  Cases_on `ctx_has_dalloca C` >> simp[] >> decide_tac
QED

Theorem cp_placing_source_access[local]:
  !D lo C form vs0 stk PG G tn fn inst s.
    cp_root36 D lo C form vs0 /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 (all_at C form 36) stk PG G tn fn inst s /\
    ~decode_stop G tn fn s ==> access_ok lo G fn inst s
Proof
  simp[cp_root36_def, o2_safe_cut_def, ptr_run_where_def, ptr_state_ok_def,
       gas_cut_whole] >> rpt strip_tac >> metis_tac[]
QED

Theorem cp_chrono_active[local]:
  ptr_chrono_history vs C h a ==> active_inst a.po_fn a.po_inst a.po_state
Proof
  strip_tac >> drule ptr_chrono_history_reachable >>
  simp[ptr_observation_reachable_def] >>
  metis_tac[o1LowerDloadGhostTheory.frame_reachable_active_inst]
QED

Theorem cp_op_prov_some[local]:
  op_prov G op = SOME r ==> ?v. op = Var v /\ FLOOKUP G v = SOME r
Proof
  Cases_on `op` >> simp[op_prov_def]
QED

Theorem cp_op_prov_var[local]:
  op_prov G (Var v) = FLOOKUP G v
Proof
  simp[op_prov_def]
QED

Theorem cp_all_at_pair[local]:
  MEM g (ctx_fn_names C) /\
  LIST_REL rel (all_at C form i).ctx_functions (all_at C form j).ctx_functions ==>
  rel (form i g) (form j g) /\ MEM (form i g) (all_at C form i).ctx_functions
Proof
  simp[ctx_fn_names_def, all_at_def, MEM_EL, LIST_REL_EL_EQN] >>
  rpt strip_tac >> fs[EL_MAP] >> qexists_tac `n` >> simp[EL_MAP]
QED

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
    (!m0 ir se. cr_write_no_exception (all_at C form 37) (form 37 g) PG0 s m0 ir se) ==>
    cr_src_recorded_write C form g PG0 eom s /\
    cr_unrecorded_write_placed psites eom (all_at C form 37) (form 37 g)
      PG0 s m jr se
Proof
  rpt gen_tac >> strip_tac >>
  `fn_entry_state (form 37 g) s` by fs[cp_entry37_def] >>
  mp_tac (Q.SPECL [`rpolicy`,
    `walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)`,
    `C`,`form`,`g`,`D`,`lo`,`eom`,`vs0`,`R`,`lp`,`positions`,`stk`,`PG`,`G`,`tn`,`ei`,`s`,
    `h0`,`a0`,`ht0`,`done0`,`tokens_e`,`registry_e`,`births_e`,`PT_e`,`TG_e`,`saved_e`,
    `entries_e`,`H0`,`calls0`,`ws0`,`PG0`] cp_restart_paired_history) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `eom <= dyn_floor (all_at C form 36) vs0` by
    (irule cp_placing_dyn_floor >> qexists_tac `all_at C form 37` >>
     fs[cp_root36_def, cp_stage_def]) >>
  `!m0 ir te PG1 G1 tn1 fn inst u op i.
    run_blocks m0 (all_at C form 37) (form 37 g) s = IntRet ir te /\
    frame_reachable_from F (form 37 g) [] PG0 FEMPTY entry_taint s
      (all_at C form 37) [] PG1 G1 tn1 fn inst u /\
    cl_writes inst u op i ==>
    (!b sz. op_prov G1 op = SOME (b,sz) ==>
      cl_in_range (b,sz) i /\ (b < eom ==> MEM (SOME (b,sz)) PG0)) /\
    (op_prov G1 op = NONE /\ i < eom ==>
      ?aid site. FLOOKUP psites aid = SOME site /\ cl_in_range site i)` suffices_by
    (simp[cr_src_recorded_write_def, cr_unrecorded_write_placed_def, cl_point_def] >>
     metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `~in_revert_forward fn u` by
    (qpat_assum `!m0 ir se. cr_write_no_exception _ _ _ _ m0 ir se`
       (qspecl_then [`m0`,`ir`,`te`] (fn th =>
         first_assum (mp_tac o MATCH_MP (PURE_REWRITE_RULE [cr_write_no_exception_def] th)))) >>
     disch_then (qspecl_then [`PG1`,`G1`,`tn1`,`fn`,`inst`,`u`,`op`,`i`] mp_tac) >> simp[]) >>
  `fn = form 37 g` by
    (drule cp_own_restart_function >> simp[]) >>
  qpat_x_assum `!stk1 PG1 G1 tn1 fn inst u. frame_reachable_from _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ==> _`
    (qspecl_then [`[]`,`PG1`,`G1`,`tn1`,`fn`,`inst`,`u`] mp_tac) >>
  simp[] >> strip_tac >>
  fs[cl_writes_def] >> drule cp_write_opcode_exclusions >> strip_tac >>
  `EVERY fn_inst_wf (all_at C form 37).ctx_functions /\
   EVERY wf_function (all_at C form 37).ctx_functions` by
    fs[cp_stage_def, fnScheduleContextShapeTheory.o1_ctx_shape_at_components,
       EVERY_MEM, o1_fn_shape_at_components] >>
  `MEM at.po_fn (all_at C form 37).ctx_functions` by
    (qpat_assum `ptr_chrono_history vs0 (all_at C form 37) (ht0 ++ ext) at`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] cp_source_inst_wf)) >> simp[]) >>
  `wf_function at.po_fn` by fs[EVERY_MEM] >>
  `at.po_inst = inst` by metis_tac[] >>
  `active_inst at.po_fn at.po_inst at.po_state` by
    (qpat_assum `ptr_chrono_history vs0 (all_at C form 37) (ht0 ++ ext) at`
       (ACCEPT_TAC o MATCH_MP cp_chrono_active)) >>
  `?target_bb. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME target_bb /\
     get_instruction target_bb at.po_state.vs_inst_idx = SOME at.po_inst` by
    (irule dftGasFromListLookupTheory.wf_active_lookup >> simp[]) >>
  pop_assum strip_assume_tac
  >| [ALL_TAC,
      (rename1 `revert_forward_pair bb cut_i cut_j` >>
       `target_bb = bb` by
         (qpat_assum `lookup_block _ _ = SOME target_bb` mp_tac >>
          qpat_assum `lookup_block _ _ = SOME bb` mp_tac >>
          POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[optionTheory.SOME_11]) >>
       qpat_x_assum `target_bb = bb` SUBST_ALL_TAC >>
       `cut_i < u.vs_inst_idx` by
         (qpat_assum `at.po_state = u` (fn eq =>
          qpat_assum `cut_i < at.po_state.vs_inst_idx` (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
       mp_tac (Q.SPECL [`bb`,`cut_i`,`cut_j`,`at.po_state.vs_inst_idx`,`inst`]
         lowerDloadPtrForwardTheory.revert_forward_pair_interval_opcode) >>
       impl_tac >-
         (qpat_x_assum `cut_i < at.po_state.vs_inst_idx` mp_tac >> simp[] >> decide_tac) >>
       rpt strip_tac >> fs[] >> decide_tac),
      (`target_bb = bb` by
         (qpat_assum `lookup_block _ _ = SOME target_bb` mp_tac >>
          qpat_assum `lookup_block _ _ = SOME bb` mp_tac >>
          POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[optionTheory.SOME_11]) >>
       qpat_x_assum `target_bb = bb` SUBST_ALL_TAC >>
       `get_instruction bb at.po_state.vs_inst_idx = SOME inst` by fs[] >>
       mp_tac (Q.INST [`bb` |-> `bb`,`s` |-> `at.po_state`,`inst` |-> `inst`] decode_suffix_pure_head) >>
       impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
       disch_then (mp_tac o CONJUNCT1) >> rpt strip_tac >> fs[])]
  >>
  `concretize_inst_with_positions (lp a.po_fn) a.po_inst = a.po_inst` by
    (irule concretizeStepShapeTheory.concretize_positions_other_opcode >>
     qpat_assum `concretize_inst_with_positions (lp a.po_fn) a.po_inst = inst` (fn eq => REWRITE_TAC[eq]) >>
     fs[]) >>
  `at.po_inst = a.po_inst` by metis_tac[] >>
  `~decode_stop at.po_prov at.po_taint at.po_fn at.po_state` by
    (strip_tac >> drule_all decode_stop_head_opcode >> fs[]) >>
  `~decode_stop a.po_prov a.po_taint a.po_fn a.po_state` by
    (qpat_assum `!h a ht at done tokens registry births PT TG saved entries H calls ws.
       ptr_paired_prefix _ _ _ _ _ _ _ h a ht at done tokens registry births PT TG saved entries H calls ws /\ _ ==> _`
       (qspecl_then [`h`,`a`,`ht0 ++ ext`,`at`,`done`,`tokens_e`,`registry`,`births`,`PT`,`TG`,`saved`,`entries`,`H`,`calls`,`ws`] mp_tac) >> simp[]) >>
  qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ h a _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (SPEC_ALL ptr_paired_prefix_endpoint)) >>
  qpat_assum `ptr_paired_prefix _ _ _ _ _ _ _ h a _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP cp_prefix_geometry) >>
  `EVERY fn_inst_wf (all_at C form 36).ctx_functions` by
    fs[cp_stage_def, fnScheduleContextShapeTheory.o1_ctx_shape_at_components,
       EVERY_MEM, o1_fn_shape_at_components] >>
  qpat_assum `ptr_chrono_history vs0 (all_at C form 36) h a`
    (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] cp_source_inst_wf)) >> simp[] >> strip_tac >>
  `fn_inst_wf a.po_fn` by fs[EVERY_MEM] >>
  `EVERY (\bb. EVERY (\inst. inst.inst_opcode = NOP ==> inst.inst_outputs = [])
      bb.bb_instructions) a.po_fn.fn_blocks` by
    (qpat_assum `fn_inst_wf a.po_fn` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[EVERY_MEM] >> metis_tac[concretizePtrOwnedAssignPrefixTheory.ptr_assign_prefix_nop_outputs]) >>
  `a.po_inst = inst` by metis_tac[] >>
  `a.po_inst.inst_opcode <> NOP` by fs[] >>
  `~in_revert_forward a.po_fn a.po_state` by
    (strip_tac >> drule_all concretizePtrForwardingTransportTheory.ptr_paired_cursor_forwarding >> fs[]) >>
  `access_ok lo a.po_prov a.po_fn a.po_inst a.po_state` by
    (mp_tac (Q.SPECL [`D`,`lo`,`C`,`form`,`vs0`,`a.po_stack`,`a.po_params`,`a.po_prov`,
       `a.po_taint`,`a.po_fn`,`a.po_inst`,`a.po_state`] cp_placing_source_access) >> simp[]) >>
  `!b sz. op_prov G1 op = SOME (b,sz) /\ b < eom ==> MEM (SOME (b,sz)) PG0` by
    (qpat_assum `!v b sz. FLOOKUP G1 v = SOME (b,sz) /\ b < eom ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[cp_op_prov_some]) >>
  `!r. op_prov G1 op = SOME r <=> op_prov at.po_prov op = SOME r \/
      ?token aid. op_prov TG op = SOME (token,aid) /\ MEM token (TL tokens_e) /\
                  FLOOKUP positions (Allocation aid) = SOME r` by
    (qpat_assum `cp_record_relation positions _ [] _ G1 at _`
       (mp_tac o SIMP_RULE (srw_ss()) [cp_record_relation_def, LET_THM]) >>
     POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
     mp_tac (Q.INST [`G1` |-> `G1`, `G2` |-> `at.po_prov`, `G3` |-> `TG`,
       `rel` |-> `\p t tag. !r. p = SOME r <=> t = SOME r \/
          ?token aid. tag = SOME (token,aid) /\ MEM token (TL tokens_e) /\
                      FLOOKUP positions (Allocation aid) = SOME r`] cp_rel_op_prov) >> simp[]) >>
  mp_tac (Q.SPECL [`rpolicy`,
    `walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)`,
    `C`,`form`,`g`,`D`,`lo`,`eom`,`vs0`,`R`,`lp`,`positions`,
    `h`,`a`,`ht0 ++ ext`,`at`,`done`,`tokens_e`,`registry`,`births`,`PT`,`TG`,`saved`,`entries`,`H`,`calls`,`ws`]
    cp_pairing_record_support) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `(!r. op_prov at.po_prov op = SOME r ==>
       op_prov a.po_prov op = SOME r /\ op_prov TG op = NONE) /\
   (!r. op_prov TG op = NONE /\ op_prov a.po_prov op = SOME r ==>
       op_prov at.po_prov op = SOME r)` by
    (qpat_assum `!v site. FLOOKUP at.po_prov v = SOME site ==> _` mp_tac >>
     qpat_assum `!v site. FLOOKUP TG v = NONE /\ FLOOKUP a.po_prov v = SOME site ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     drule cp_op_prov_some >> strip_tac >> fs[cp_op_prov_var] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `0 < len` by decide_tac >>
  `op_prov TG op = NONE ==> op_prov G1 op = op_prov a.po_prov op` by
    (qpat_assum `!r. op_prov G1 op = SOME r <=> _` mp_tac >>
     qpat_assum `!r. op_prov at.po_prov op = SOME r ==> _` mp_tac >>
     qpat_assum `!r. op_prov TG op = NONE /\ op_prov a.po_prov op = SOME r ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >> fs[] >>
     `!r. op_prov G1 op = SOME r <=> op_prov a.po_prov op = SOME r` by metis_tac[] >>
     Cases_on `op_prov G1 op` >> Cases_on `op_prov a.po_prov op` >> fs[] >> metis_tac[]) >>
  `!tok aid site. op_prov TG op = SOME (tok,aid) /\
    FLOOKUP positions (Allocation aid) = SOME site ==>
    op_prov G1 op = if MEM tok (TL tokens_e) then SOME site else NONE` by
    (qpat_assum `!r. op_prov G1 op = SOME r <=> _` mp_tac >>
     qpat_assum `!r. op_prov at.po_prov op = SOME r ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     `op_prov at.po_prov op = NONE` by (Cases_on `op_prov at.po_prov op` >> fs[] >> metis_tac[]) >>
     `!r. op_prov G1 op = SOME r <=> MEM tok (TL tokens_e) /\ site = r` by
       (gen_tac >> fs[] >> metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
     Cases_on `MEM tok (TL tokens_e)` >> Cases_on `op_prov G1 op` >> fs[] >>
     rename1 `op_prov G1 op = SOME r0` >>
     qpat_x_assum `!r. r0 = r <=> site = r` (qspec_then `r0` mp_tac) >> simp[]) >>
  `i < lo ==> ?aid site. FLOOKUP psites aid = SOME site /\ cl_in_range site i` by
    (qpat_assum `cp_psites_cover lo positions form g psites`
       (mp_tac o REWRITE_RULE [cp_psites_cover_def]) >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >> qexistsl_tac [`k0`,`(0,lo)`] >>
     simp[cl_in_range_def]) >>
  `!src_off b sz. op_prov a.po_prov op = SOME (b,sz) /\
      MEM (src_off,len) (source_memory_write_ranges a.po_inst a.po_state) ==>
      b <= src_off /\ src_off + len <= b + sz` by
    (rpt strip_tac >> drule cp_op_prov_some >> strip_tac >>
     `mem_write_ops a.po_inst = SOME wo` by simp[] >>
     `wo.iao_ofst = Var v` by fs[] >>
     `len <> 0` by decide_tac >> drule_all access_ok_write_site_bounds >> simp[]) >>
  rename1 `eval_operand op u = SOME addrword` >>
  `op_prov TG op = NONE /\
     MEM (w2n addrword,len) (source_memory_write_ranges a.po_inst a.po_state) ==>
     !b sz. op_prov G1 op = SOME (b,sz) ==>
       cl_in_range (b,sz) i /\ (b < eom ==> MEM (SOME (b,sz)) PG0)` by
    (strip_tac >> rpt gen_tac >> strip_tac >> conj_tac
     >- (`op_prov a.po_prov op = SOME (b,sz)` by
           (qpat_assum `op_prov TG op = NONE ==> _` mp_tac >>
            qpat_assum `op_prov TG op = NONE` mp_tac >>
            qpat_assum `op_prov G1 op = SOME (b,sz)` mp_tac >>
            POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
         `b <= w2n addrword /\ w2n addrword + len <= b+sz` by
           (qpat_assum `!src_off b sz. op_prov a.po_prov op = SOME (b,sz) /\ _ ==> _`
              (qspecl_then [`w2n addrword`,`b`,`sz`] irule) >> simp[]) >>
         simp[cl_in_range_def] >> decide_tac) >>
     strip_tac >>
     qpat_assum `!b sz. op_prov G1 op = SOME (b,sz) /\ b < eom ==> _`
       (qspecl_then [`b`,`sz`] irule) >> conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`rpolicy` |-> `rpolicy`,
    `view` |-> `walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)`,
    `C` |-> `C`, `form` |-> `form`, `g` |-> `g`, `D` |-> `D`, `lo` |-> `lo`,
    `eom` |-> `eom`, `vs0` |-> `vs0`, `R` |-> `R`, `lp` |-> `lp`, `positions` |-> `positions`,
    `h` |-> `h`, `a` |-> `a`, `ht` |-> `ht0 ++ ext`, `at` |-> `at`, `done` |-> `done`,
    `tokens` |-> `tokens_e`, `registry` |-> `registry`, `births` |-> `births`, `PT` |-> `PT`,
    `TG` |-> `TG`, `saved` |-> `saved`, `entries` |-> `entries`, `H` |-> `H`, `calls` |-> `calls`, `ws` |-> `ws`,
    `mops` |-> `SOME wo`, `rs` |-> `source_memory_write_ranges a.po_inst a.po_state`,
    `rt` |-> `source_memory_write_ranges at.po_inst at.po_state`, `off` |-> `w2n (addrword:256 word)`,
    `len` |-> `len`] cp_paired_access_ranges) >>
  impl_tac >- simp[] >> strip_tac
  >- (`op_prov a.po_prov op = NONE /\ op_prov TG op = NONE` by
        (qpat_assum `!ops. SOME wo = SOME ops ==> _` (qspec_then `wo` mp_tac) >>
         qpat_assum `wo.iao_ofst = op` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
      `op_prov G1 op = NONE` by
        (qpat_assum `op_prov TG op = NONE ==> _` mp_tac >>
         qpat_assum `op_prov TG op = NONE` mp_tac >>
         qpat_assum `op_prov a.po_prov op = NONE` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
      `op_prov at.po_prov op = NONE` by
        (qpat_assum `!r. op_prov at.po_prov op = SOME r ==> _` mp_tac >>
         qpat_assum `op_prov a.po_prov op = NONE` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `op_prov at.po_prov op` >> simp[]) >>
      `i < lo` by decide_tac >> simp[])
  >- (`op_prov TG op = NONE` by
        (qpat_assum `SOME wo = SOME ops` mp_tac >>
         qpat_assum `wo.iao_ofst = op` mp_tac >>
         qpat_assum `op_prov TG ops.iao_ofst = NONE` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
      `w2n addrword + len <= lo` by
        (qpat_assum `x = y` SUBST_ALL_TAC >> decide_tac) >>
      `MEM (w2n addrword,len) (source_memory_write_ranges a.po_inst a.po_state)` by
        (qpat_assum `MEM (off_s,len) (source_memory_write_ranges a.po_inst a.po_state)` mp_tac >>
         qpat_assum `off_s = w2n x` mp_tac >> qpat_assum `x = y` mp_tac >>
         qpat_assum `w2n addrword = w2n y` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
      `i < lo` by decide_tac >>
      conj_tac
      >- (qpat_assum `op_prov TG op = NONE /\ _ ==> !b sz. _` mp_tac >>
          qpat_assum `op_prov TG op = NONE` mp_tac >>
          qpat_assum `MEM (w2n addrword,len) (source_memory_write_ranges a.po_inst a.po_state)` mp_tac >>
          POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
      strip_tac >> qpat_assum `i < lo ==> _` irule >> first_assum ACCEPT_TAC)
  >- (`op_prov TG op = NONE` by
        (qpat_assum `SOME wo = SOME ops` mp_tac >>
         qpat_assum `wo.iao_ofst = op` mp_tac >>
         qpat_assum `op_prov TG ops.iao_ofst = NONE` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
      `dyn_floor (all_at C form 36) vs0 <= w2n addrword` by
        (qpat_assum `x = y` SUBST_ALL_TAC >> decide_tac) >>
      `MEM (w2n addrword,len) (source_memory_write_ranges a.po_inst a.po_state)` by
        (qpat_assum `MEM (off_s,len) (source_memory_write_ranges a.po_inst a.po_state)` mp_tac >>
         qpat_assum `off_s = w2n x` mp_tac >> qpat_assum `x = y` mp_tac >>
         qpat_assum `w2n addrword = w2n y` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
      `eom <= i` by decide_tac >>
      conj_tac
      >- (qpat_assum `op_prov TG op = NONE /\ _ ==> !b sz. _` mp_tac >>
          qpat_assum `op_prov TG op = NONE` mp_tac >>
          qpat_assum `MEM (w2n addrword,len) (source_memory_write_ranges a.po_inst a.po_state)` mp_tac >>
          POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
      strip_tac >> `F` by decide_tac >> fs[]) >>
  `op = Var v` by fs[] >>
  `op_prov TG op = SOME (token,aid)` by fs[cp_op_prov_var] >>
  `op_prov G1 op = if MEM token (TL tokens_e) then SOME (pa,sz) else NONE` by
    (qpat_assum `!tok aid site. op_prov TG op = SOME (tok,aid) /\ _ ==> _`
       (qspecl_then [`token`,`aid`,`(pa,sz)`] mp_tac) >> simp[]) >>
  `cl_in_range (pa,sz) i` by (simp[cl_in_range_def] >> decide_tac) >>
  conj_tac
  >- (Cases_on `MEM token (TL tokens_e)` >> fs[] >> metis_tac[]) >>
  strip_tac >>
  `~MEM token (TL tokens_e)` by (strip_tac >> fs[]) >>
  `LENGTH tokens_e = SUC (LENGTH a.po_stack)` by decide_tac >>
  `d = LENGTH a.po_stack` by
    (qpat_assum `d <= LENGTH a.po_stack` mp_tac >>
     qpat_assum `EL (LENGTH a.po_stack - d) tokens_e = token` mp_tac >>
     qpat_assum `~MEM token (TL tokens_e)` mp_tac >>
     qpat_assum `LENGTH tokens_e = SUC (LENGTH a.po_stack)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `tokens_e` >> simp[] >> rpt strip_tac >>
     Cases_on `LENGTH a.po_stack - d`
     >- decide_tac >>
     fs[] >> rename1 `EL k tail = token` >>
     `k < LENGTH tail` by decide_tac >> metis_tac[EL_MEM]) >>
  `EL (LENGTH h - 1) h = a` by
    (qpat_assum `LAST h = a` mp_tac >> qpat_assum `h <> []` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[LAST_EL, arithmeticTheory.PRE_SUB1]) >>
  `vs0.vs_allocas = FEMPTY` by fs[cp_root36_def] >>
  `LENGTH h - 1 < LENGTH h` by
    (qpat_assum `h <> []` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `h` >> simp[]) >>
  qpat_x_assum `d = LENGTH a.po_stack` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`vs` |-> `vs0`, `C` |-> `all_at C form 36`, `h` |-> `h`,
    `endpoint` |-> `a`, `j` |-> `LENGTH h - 1`, `d` |-> `LENGTH a.po_stack`,
    `aid` |-> `aid`, `site` |-> `(b,sz)`]
    concretizePtrOwnerDemandTheory.ptr_chrono_owner_allocation_inst) >>
  impl_tac >-
    (qpat_assum `EL (LENGTH h - 1) h = a` (fn eq => REWRITE_TAC [eq]) >>
     ASM_REWRITE_TAC [arithmeticTheory.LESS_EQ_REFL]) >>
  qpat_assum `EL (LENGTH h - 1) h = a` (fn eq => REWRITE_TAC [eq]) >>
  simp[concretizePtrOwnerPathTheory.ptr_owner_view_current] >> strip_tac >>
  `MEM g (ctx_fn_names C)` by fs[cp_stage_def] >>
  mp_tac (Q.INST [`rel` |-> `ptr_paired_code R lp (positions:allocation |-> num # num)`, `i` |-> `36`, `j` |-> `37`,
    `C` |-> `C`, `form` |-> `form`, `g` |-> `g`] cp_all_at_pair) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  `a.po_fn.fn_name = (form 36 g).fn_name` by
    (qpat_assum `!f f'. ptr_paired_code R lp positions f f' ==> _` (fn th =>
       qpat_assum `ptr_paired_code R lp positions a.po_fn at.po_fn`
         (mp_tac o MATCH_MP (Q.SPECL [`a.po_fn`, `at.po_fn`] th))) >>
     qpat_assum `!f f'. ptr_paired_code R lp positions f f' ==> _` (fn th =>
       qpat_assum `ptr_paired_code R lp positions (form 36 g) (form 37 g)`
         (mp_tac o MATCH_MP (Q.SPECL [`form 36 g`,`form 37 g`] th))) >>
     qpat_assum `at.po_fn = form 37 g` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `ctx_wf (all_at C form 36)` by
    fs[cp_stage_def, fnScheduleContextShapeTheory.o1_ctx_shape_at_components] >>
  `lookup_function a.po_fn.fn_name (all_at C form 36).ctx_functions = SOME a.po_fn` by
    (irule functionInlinerSiteShapeTheory.ctx_wf_lookup_function_self >> simp[]) >>
  `lookup_function a.po_fn.fn_name (all_at C form 36).ctx_functions = SOME (form 36 g)` by
    (qpat_assum `a.po_fn.fn_name = (form 36 g).fn_name` (fn eq => REWRITE_TAC[eq]) >>
     irule functionInlinerSiteShapeTheory.ctx_wf_lookup_function_self >> simp[]) >>
  `a.po_fn = form 36 g` by
    (qpat_assum `lookup_function _ _ = SOME a.po_fn` mp_tac >>
     qpat_assum `lookup_function _ _ = SOME (form 36 g)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[optionTheory.SOME_11]) >>
  rename1 `allocation_inst.inst_opcode = ALLOCA` >>
  `FLOOKUP psites aid = SOME (pa,sz)` by
    (qpat_assum `cp_psites_cover lo positions form g psites`
       (mp_tac o Q.SPECL [`allocation_inst`,`(pa,sz)`] o CONJUNCT2 o
          REWRITE_RULE [cp_psites_cover_def]) >>
     qpat_assum `MEM allocation_inst (fn_insts a.po_fn)` mp_tac >>
     qpat_assum `a.po_fn = form 36 g` mp_tac >>
     qpat_assum `allocation_inst.inst_opcode = ALLOCA` mp_tac >>
     qpat_assum `allocation_inst.inst_id = aid` mp_tac >>
     qpat_assum `FLOOKUP positions (Allocation aid) = SOME (pa,sz)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  qexistsl_tac [`aid`,`(pa,sz)`] >> ASM_REWRITE_TAC []
QED
