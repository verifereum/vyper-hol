Theory o2FrameRunnerStatement
Ancestors
  decodeStopReach
  o2MiddleStretchDefs fmpStageRel gasCount gasOracleReplay
  ptrSafeRun arithmetic rich_list
  ptrDiscipline contextCodegenRel o1LowerDloadShared
  passSimulationDefs venomExecSemantics venomState venomInst finite_map list
  o2RunStackEvents gasEventPadding

Definition frame_gas_link_def:
  frame_gas_link del C fn gs p s t <=>
    (gs = p ++ s.vs_gas_readings \/
     s.vs_gas_readings = [] /\ isPREFIX gs p /\
     EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
    (!fuel. gas_event_pad del (frame_events_rest fuel C fn s)
              s.vs_gas_readings t.vs_gas_readings)
End

val o2_frame_run_statement = ``
  (!a b. Stack a b <=>
     LIST_REL (\f g. g = f with cf_state :=
       (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) a b) /\
  (!p i G tn s. Reach p i G tn s <=>
     !zs. ?ss. Stack stk ss /\
       frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
         (root with vs_gas_readings := p ++ zs) X ss PG G tn
         fn i (s with vs_gas_readings := zs)) /\
  (!s t. Align s t = (s with vs_gas_readings := t.vs_gas_readings)) /\
  (!D sm lo fl G tn s t.
     Frame D sm lo fl G tn s t ==>
     LIST_REL (request_agree_except D) s.vs_requests t.vs_requests /\
     (!D'. LIST_REL (request_agree_except D') s.vs_requests t.vs_requests ==>
       Frame D' sm lo fl G tn s t) /\
     (!zs. Frame D sm lo fl G tn
       (s with vs_gas_readings := zs) (t with vs_gas_readings := zs))) /\
  (!D p sm lo fl G tn i b b' s t.
     Point D p sm lo fl G tn i b b' s t <=>
       Root D /\ Frame D sm lo fl G tn (Align s t) t /\
       DRESTRICT sm {key | FST key < eb} = sm0 /\
       (~fn_is_context_entry X fn ==> fl = fl0) /\
       Reach p i G tn s /\ active_inst fn i s /\ ~s.vs_halted /\
       lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
       get_instruction b s.vs_inst_idx = SOME i /\
       lookup_block t.vs_current_bb fn'.fn_blocks = SOME b' /\
       (!x y. same_after_assigns
                (REVERSE (TAKE t.vs_inst_idx b'.bb_instructions)) x y ==>
              eval_operand x t = eval_operand y t) /\
       (!x y. revert_forward_pair b x y ==>
              ~(x < s.vs_inst_idx /\ s.vs_inst_idx <= y))) /\
  (!b t n u c. Prefix b t n u c <=>
     (!k. fmp_target_run k X' fn'.fn_name t n u) /\
     EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE)
       (TAKE n (DROP t.vs_inst_idx b.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE n (DROP t.vs_inst_idx b.bb_instructions))) = c) /\
  (!D r r'. StopRel D r r' <=>
     case (r,r') of
       (Halt a,Halt b) => dead_result_rel D r r'
     | (Abort a s,Abort b t) =>
         a = b /\ s.vs_returndata = t.vs_returndata /\
         LIST_REL (request_agree_except D) s.vs_requests t.vs_requests
     | _ => F) /\
  (!C g b s k. RunFrom C g b s k =
     case exec_block k C b s of
       OK u => if u.vs_halted then Halt u else run_blocks k C g u
     | r => r) /\
  lookup_function fn'.fn_name X'.ctx_functions = SOME fn' /\
  (* The ordinary non-terminator and the inserted target instructions. *)
  (!D p sm lo fl G tn i b b' s t u.
     Point D p sm lo fl G tn i b b' s t /\
     (gs = p ++ s.vs_gas_readings \/
      s.vs_gas_readings = [] /\ isPREFIX gs p /\
      EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
     ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
     i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
     step_inst 0 X i (Align s t) = OK u ==>
     ?n v sm1 lo1 j.
       Prefix b' t n v (if i.inst_opcode = GAS then 1 else 0) /\
       Point D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0)
                     t.vs_gas_readings)
         sm1 lo1 fl (step_prov PG G i u) (step_taint i (Align s t) u tn)
         j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v) /\
  (* A jump and its successor's entry prefix. *)
  (!D p sm lo fl G tn i b b' s t u.
     Point D p sm lo fl G tn i b b' s t /\
     (gs = p ++ s.vs_gas_readings \/
      s.vs_gas_readings = [] /\ isPREFIX gs p /\
      EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
     ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
     is_terminator i.inst_opcode /\ i.inst_opcode <> RET /\
     step_inst 0 X i (Align s t) = OK u /\ ~u.vs_halted ==>
     ?v. (!k. exec_block k X' b' t = OK v) /\ ~v.vs_halted /\
       v.vs_gas_readings = t.vs_gas_readings /\
       ((!s1. enters_block fn u s1 ==>
          ?b1 b1' j tphi n t1 sm1 lo1 fl1.
            enters_block fn' v tphi /\
            lookup_block tphi.vs_current_bb fn'.fn_blocks = SOME b1' /\
            Prefix b1' tphi n t1 0 /\
            Point D p sm1 lo1 fl1 (entry_prov fn u G)
              (entry_taint_vars fn u tn) j b1 b1' s1 t1) /\
        ((?k. terminates (run_blocks k X' fn' v)) ==>
           ?s1. enters_block fn u s1))) /\
  (* Halts and aborts, including corridors that exit the block. *)
  (!D p sm lo fl G tn i b b' s t r.
     Point D p sm lo fl G tn i b b' s t /\ i.inst_opcode <> INVOKE /\
     (gs = p ++ s.vs_gas_readings \/
      s.vs_gas_readings = [] /\ isPREFIX gs p /\
      EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
     (if decode_stop G tn fn s \/ in_revert_forward fn s then
        exec_block 0 X b (Align s t) = r
      else
        step_inst 0 X i (Align s t) = r \/
        (?u. is_terminator i.inst_opcode /\ u.vs_halted /\
             step_inst 0 X i (Align s t) = OK u /\ r = Halt u)) /\
     ((?u. r = Halt u) \/ (?a u. r = Abort a u)) ==>
     ?r'. (!k. exec_block k X' b' t = r') /\ StopRel D r r') /\
  (* The focus's own RET and its return observations. *)
  (!D p sm lo fl G tn i b b' s t ir u.
     Point D p sm lo fl G tn i b b' s t /\
     (gs = p ++ s.vs_gas_readings \/
      s.vs_gas_readings = [] /\ isPREFIX gs p /\
      EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
     step_inst 0 X i (Align s t) = IntRet ir u ==>
     ?jr v. (!k. exec_block k X' b' t = IntRet jr v) /\
       i.inst_opcode = RET /\ u = Align s t /\ ~fn_is_context_entry X fn /\
       ir.iret_values = jr.iret_values /\
       ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
       ld_memory_agree (fmp_ld_sites sm0) (fmp_memory_ceiling eom fl0)
         tn.t_mem u.vs_memory v.vs_memory /\
       ld_shared_agree D u.vs_call_ctx.cc_address tn u v /\
       u.vs_returndata = v.vs_returndata) /\
  (* Backward termination at a non-call cut. *)
  (!D p sm lo fl G tn i b b' s t k.
     Point D p sm lo fl G tn i b b' s t /\ i.inst_opcode <> INVOKE /\
     (gs = p ++ s.vs_gas_readings \/
      s.vs_gas_readings = [] /\ isPREFIX gs p /\
      EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
     terminates (exec_block k X' b' t) ==>
     if decode_stop G tn fn s \/ in_revert_forward fn s then
       ?a u. !j. exec_block j X b (Align s t) = Abort a u
     else terminates (step_inst 0 X i (Align s t))) /\
  (* One call, on the source's own readings, padded against the target's. *)
  (!p sm lo fl G tn i b b' s t.
     (?D. Point D p sm lo fl G tn i b b' s t) /\ i.inst_opcode = INVOKE /\
     frame_gas_link (\e. FST e <> fn.fn_name /\ Del e) X fn gs p s t ==>
     ?n t0 i'.
       Prefix b' t n t0 0 /\ i'.inst_opcode = INVOKE /\
       get_instruction b' t0.vs_inst_idx = SOME i' /\
       !D. Point D p sm lo fl G tn i b b' s t ==>
         runs_rel
           (\r r'. case (r,r') of
             (OK u,OK v) =>
               ?pre sm1 lo1 j tn1 ns nt.
                 u.vs_gas_readings = DROP ns s.vs_gas_readings /\
                 v.vs_gas_readings = DROP nt t0.vs_gas_readings /\
                 (!fuel. gas_event_pad (\e. FST e <> fn.fn_name /\ Del e)
                    (frame_events_rest fuel X fn (u with vs_inst_idx := SUC s.vs_inst_idx))
                    u.vs_gas_readings v.vs_gas_readings) /\
                 (u.vs_gas_readings <> [] ==>
                  !k w. step_inst k X i s = OK w ==>
                    pre = gas_prefix
                      (gas_count_step k X i s) s.vs_gas_readings) /\
                 (u.vs_gas_readings = [] ==>
                  ?m. pre = s.vs_gas_readings ++ REPLICATE m 0w) /\
                 Point D (p ++ pre) sm1 lo1 fl
                   (DRESTRICT G (COMPL (set i.inst_outputs))) tn1 j b b'
                   (u with vs_inst_idx := SUC s.vs_inst_idx)
                   (v with vs_inst_idx := SUC t0.vs_inst_idx)
           | _ => StopRel D r r')
           (\k. step_inst k X i s)
           (\k. step_inst k X' i' t0)) ==>
  !p sm lo G tn i b b' s t.
    frame_gas_link (\e. FST e <> fn.fn_name /\ Del e) X fn gs p s t ==>
      !D. Point D p sm lo fl0 G tn i b b' s t ==>
        runs_rel
          (\r r'. case (r,r') of
            (IntRet ir u, IntRet jr v) =>
              (?ri ss G1 tn1.
                 ri.inst_opcode = RET /\ Stack stk ss /\ active_inst fn ri u /\
                 frame_reachable (root with vs_gas_readings := p ++ s.vs_gas_readings)
                   X ss PG G1 tn1 fn ri u /\
                 ld_memory_agree (fmp_ld_sites sm0)
                   (fmp_memory_ceiling eom fl0) tn1.t_mem u.vs_memory v.vs_memory /\
                 ld_shared_agree D u.vs_call_ctx.cc_address tn1
                   (u with vs_gas_readings := v.vs_gas_readings) v) /\
              ir.iret_values = jr.iret_values /\
              ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
              u.vs_returndata = v.vs_returndata
          | _ => StopRel D r r')
          (RunFrom X fn b s)
          (RunFrom X' fn' b' t)
``;

val _ = if type_of o2_frame_run_statement = bool then
  print "o2_frame_run: bool\n"
  else raise Fail "o2_frame_run has wrong type";
val _ = print (String.concatWith ", " (Lib.sort (fn a => fn b => String.compare(a,b) = LESS)
  (map (#1 o dest_var) (free_vars o2_frame_run_statement))) ^ "\n");

