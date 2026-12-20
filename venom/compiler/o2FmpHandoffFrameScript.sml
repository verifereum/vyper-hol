Theory o2FmpHandoffFrame
Ancestors
  o2FrameRunner o2FmpFrameInvariant o2FmpLoweringHandoffDefs
  fmpStageFocus fmpStageRel fmpStageReclaimSound fmpAnalysisDefs
  ptrSafeRun ptrDiscipline contextCodegenRel gasCount gasOracleReplay
  o1LowerDloadShared passSimulationDefs venomExecSemantics venomState
  venomInst words finite_map list
  o2RunStackEvents gasEventPadding rich_list

Datatype:
  fmp_handoff_frame_args = <|
    hfr_source : venom_context;
    hfr_target : venom_context;
    hfr_fn : ir_function;
    hfr_fn' : ir_function;
    hfr_root : venom_state;
    hfr_raw_fmp : bytes32;
    hfr_eom : num;
    hfr_stack : call_frame list;
    hfr_params : (num # num) option list;
    hfr_infos : fmp_info_map;
    hfr_context : venom_context;
    hfr_runner : string;
    hfr_entry_lo : num;
    hfr_entry_sites : (num # num, num # num) fmap;
    hfr_entry_floor : num option;
    hfr_del : string # num -> bool;
    hfr_filling : bytes32 list
  |>
End

Definition fmp_handoff_frame_def:
  fmp_handoff_frame fr restored D sm lo fl G tn s t <=>
    let fmp0 = w2n fr.hfr_root.vs_initial_fmp in
    let raw0 = w2n fr.hfr_raw_fmp in
    ?seed.
      (fn_is_context_entry fr.hfr_source fr.hfr_fn ==> fl = NONE \/ fl = SOME seed) /\
      fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed D sm
        fmp0 raw0 fr.hfr_eom (fmp_frame_base raw0 fr.hfr_stack)
        fr.hfr_entry_lo lo restored fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn s t fl /\
      fmp_stretch_frame_inv fr.hfr_infos fr.hfr_context fr.hfr_runner seed
        fr.hfr_source fr.hfr_fn fr.hfr_fn' fmp0 raw0 fr.hfr_eom
        sm fr.hfr_stack fl fr.hfr_entry_lo lo s /\
      source_frame_sites raw0 fr.hfr_stack fr.hfr_params G fr.hfr_fn s
End

Definition fmp_handoff_reach_def:
  fmp_handoff_reach fr p i G tn s <=>
    !zs. ?ss. stack_gas_variant fr.hfr_stack ss /\
      frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
        (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ zs))
        fr.hfr_source ss fr.hfr_params G tn fr.hfr_fn i
        (s with vs_gas_readings := zs)
End

Definition fmp_handoff_align_def:
  fmp_handoff_align s t = (s with vs_gas_readings := t.vs_gas_readings)
End

Definition fmp_handoff_root_def:
  fmp_handoff_root fr D <=>
    fmp_stretch_root D fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom
      fr.hfr_filling
End

Definition fmp_handoff_frame_pre_def:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn i s t <=>
    fmp_handoff_root fr D /\
    fmp_handoff_frame fr restored D sm lo fl G tn s t /\
    fmp_handoff_reach fr p i G tn s /\ active_inst fr.hfr_fn i s /\
    ~s.vs_halted /\ s.vs_gas_readings = t.vs_gas_readings
End

Definition fmp_handoff_point_def:
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t <=>
    fmp_handoff_frame_pre fr F D p sm lo fl G tn i (fmp_handoff_align s t) t /\
    DRESTRICT sm {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack}
      = fr.hfr_entry_sites /\
    (~fn_is_context_entry fr.hfr_source fr.hfr_fn ==> fl = fr.hfr_entry_floor) /\
    lookup_block s.vs_current_bb fr.hfr_fn.fn_blocks = SOME b /\
    get_instruction b s.vs_inst_idx = SOME i /\
    lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
    (!x y. same_after_assigns
             (REVERSE (TAKE t.vs_inst_idx b'.bb_instructions)) x y ==>
           eval_operand x t = eval_operand y t) /\
    (!x y. revert_forward_pair b x y ==>
           ~(x < s.vs_inst_idx /\ s.vs_inst_idx <= y))
End

Definition fmp_handoff_prefix_def:
  fmp_handoff_prefix fr b t n u c <=>
    (!k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name t n u) /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE)
      (TAKE n (DROP t.vs_inst_idx b.bb_instructions)) /\
    LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE n (DROP t.vs_inst_idx b.bb_instructions))) = c
End

Definition fmp_handoff_stop_rel_def:
  fmp_handoff_stop_rel D r r' <=>
    case (r,r') of
      (Halt a,Halt b) => dead_result_rel D r r'
    | (Abort a s,Abort b t) =>
        a = b /\ s.vs_returndata = t.vs_returndata /\
        LIST_REL (request_agree_except D) s.vs_requests t.vs_requests
    | _ => F
End

Definition fmp_handoff_run_from_def:
  fmp_handoff_run_from C g b s k = block_run k C g b s
End

Definition fmp_handoff_frame_transport_def:
  fmp_handoff_frame_transport fr <=>
    !D sm lo fl G tn s t.
      fmp_handoff_frame fr F D sm lo fl G tn s t ==>
      LIST_REL (request_agree_except D) s.vs_requests t.vs_requests /\
      (!D'. LIST_REL (request_agree_except D') s.vs_requests t.vs_requests ==>
        fmp_handoff_frame fr F D' sm lo fl G tn s t) /\
      (!zs. fmp_handoff_frame fr F D sm lo fl G tn
        (s with vs_gas_readings := zs) (t with vs_gas_readings := zs))
End

Definition fmp_handoff_ret_step_def:
  fmp_handoff_ret_step fr <=>
    !D p sm lo fl G tn i s t k r zs0.
      fmp_handoff_frame_pre fr T D p sm lo fl G tn i s t /\
      (fr.hfr_filling = p ++ zs0 \/
       zs0 = [] /\ isPREFIX fr.hfr_filling p /\
       EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
      i.inst_opcode = RET /\ ~fn_is_context_entry fr.hfr_source fr.hfr_fn /\
      step_inst k fr.hfr_source i s = r /\ terminates r ==>
      ?i' r'. active_inst fr.hfr_fn' i' t /\ step_inst k fr.hfr_target i' t = r' /\
        case (r,r') of
          (IntRet ir u,IntRet jr v) =>
            jr.iret_values = ir.iret_values /\
            ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
            ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling fr.hfr_eom fl)
              tn.t_mem u.vs_memory v.vs_memory /\
            ld_shared_agree D u.vs_call_ctx.cc_address tn u v /\
            u.vs_returndata = v.vs_returndata
        | (Abort _ _,Abort _ _) => fmp_handoff_stop_rel D r r'
        | _ => F
End

Definition fmp_handoff_retpc_step_def:
  fmp_handoff_retpc_step fr <=>
    !D p sm lo fl G tn i s t b' k r zs0.
      fmp_handoff_frame_pre fr F D p sm lo fl G tn i s t /\
      (fr.hfr_filling = p ++ zs0 \/
       zs0 = [] /\ isPREFIX fr.hfr_filling p /\
       EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
      lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
      i.inst_opcode = RETPC_PARAM /\ ~decode_stop G tn fr.hfr_fn s /\
      ~in_revert_forward fr.hfr_fn s /\
      step_inst k fr.hfr_source i s = r /\ terminates r ==>
      ?u n v. r = OK u /\ 1 <= n /\ n <= 2 /\
        fmp_handoff_prefix fr b' t n v 0 /\
        fmp_handoff_frame fr F D sm lo fl
          (step_prov fr.hfr_params G i u) (step_taint i s u tn)
          (u with vs_inst_idx := SUC s.vs_inst_idx) v
End

Definition fmp_handoff_ordinary_def:
  fmp_handoff_ordinary fr <=>
    !D p sm lo fl G tn i b b' s t u.
       fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
       (fr.hfr_filling = p ++ s.vs_gas_readings \/
        s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
        EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
       ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
       i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
       step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
       ?n v sm1 lo1 j.
         fmp_handoff_prefix fr b' t n v (if i.inst_opcode = GAS then 1 else 0) /\
         fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0)
                       t.vs_gas_readings)
           sm1 lo1 fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
           j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
End

Definition fmp_handoff_jump_def:
  fmp_handoff_jump fr <=>
    !D p sm lo fl G tn i b b' s t u.
       fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
       (fr.hfr_filling = p ++ s.vs_gas_readings \/
        s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
        EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
       ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
       is_terminator i.inst_opcode /\ i.inst_opcode <> RET /\
       step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u /\ ~u.vs_halted ==>
       ?v. (!k. exec_block k fr.hfr_target b' t = OK v) /\ ~v.vs_halted /\
         v.vs_gas_readings = t.vs_gas_readings /\
         ((!s1. enters_block fr.hfr_fn u s1 ==>
            ?b1 b1' j tphi n t1 sm1 lo1 fl1.
              enters_block fr.hfr_fn' v tphi /\
              lookup_block tphi.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b1' /\
              fmp_handoff_prefix fr b1' tphi n t1 0 /\
              fmp_handoff_point fr D p sm1 lo1 fl1 (entry_prov fr.hfr_fn u G)
                (entry_taint_vars fr.hfr_fn u tn) j b1 b1' s1 t1) /\
          ((?k. terminates (run_blocks k fr.hfr_target fr.hfr_fn' v)) ==>
             ?s1. enters_block fr.hfr_fn u s1))
End

Definition fmp_handoff_stop_def:
  fmp_handoff_stop fr <=>
    !D p sm lo fl G tn i b b' s t r.
       fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\ i.inst_opcode <> INVOKE /\
       (fr.hfr_filling = p ++ s.vs_gas_readings \/
        s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
        EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
       (if decode_stop G tn fr.hfr_fn s \/ in_revert_forward fr.hfr_fn s then
          exec_block 0 fr.hfr_source b (fmp_handoff_align s t) = r
        else
          step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = r \/
          (?u. is_terminator i.inst_opcode /\ u.vs_halted /\
               step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u /\ r = Halt u)) /\
       ((?u. r = Halt u) \/ (?a u. r = Abort a u)) ==>
       ?r'. (!k. exec_block k fr.hfr_target b' t = r') /\ fmp_handoff_stop_rel D r r'
End

Definition fmp_handoff_return_def:
  fmp_handoff_return fr <=>
    !D p sm lo fl G tn i b b' s t ir u.
       fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
       (fr.hfr_filling = p ++ s.vs_gas_readings \/
        s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
        EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
       step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = IntRet ir u ==>
       ?jr v. (!k. exec_block k fr.hfr_target b' t = IntRet jr v) /\
         i.inst_opcode = RET /\ u = fmp_handoff_align s t /\ ~fn_is_context_entry fr.hfr_source fr.hfr_fn /\
         ir.iret_values = jr.iret_values /\
         ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
         ld_memory_agree (fmp_ld_sites fr.hfr_entry_sites) (fmp_memory_ceiling fr.hfr_eom fr.hfr_entry_floor)
           tn.t_mem u.vs_memory v.vs_memory /\
         ld_shared_agree D u.vs_call_ctx.cc_address tn u v /\
         u.vs_returndata = v.vs_returndata
End

Definition fmp_handoff_backward_def:
  fmp_handoff_backward fr <=>
    !D p sm lo fl G tn i b b' s t k.
       fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\ i.inst_opcode <> INVOKE /\
       (fr.hfr_filling = p ++ s.vs_gas_readings \/
        s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
        EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
       terminates (exec_block k fr.hfr_target b' t) ==>
       if decode_stop G tn fr.hfr_fn s \/ in_revert_forward fr.hfr_fn s then
         ?a u. !j. exec_block j fr.hfr_source b (fmp_handoff_align s t) = Abort a u
       else terminates (step_inst 0 fr.hfr_source i (fmp_handoff_align s t))
End

Definition fmp_handoff_invoke_def:
  fmp_handoff_invoke fr <=>
    !p sm lo fl G tn i b b' s t.
       (?D. fmp_handoff_point fr D p sm lo fl G tn i b b' s t) /\ i.inst_opcode = INVOKE /\
       (fr.hfr_filling = p ++ s.vs_gas_readings \/
        s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
        EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
       (!fuel. gas_event_pad (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
                 (frame_events_rest fuel fr.hfr_source fr.hfr_fn s)
                 s.vs_gas_readings t.vs_gas_readings) ==>
       ?n t0 i'.
         fmp_handoff_prefix fr b' t n t0 0 /\ i'.inst_opcode = INVOKE /\
         get_instruction b' t0.vs_inst_idx = SOME i' /\
         !D. fmp_handoff_point fr D p sm lo fl G tn i b b' s t ==>
           runs_rel
             (\r r'. case (r,r') of
               (OK u,OK v) =>
                 ?pre sm1 lo1 j tn1 ns nt.
                   u.vs_gas_readings = DROP ns s.vs_gas_readings /\
                   v.vs_gas_readings = DROP nt t0.vs_gas_readings /\
                   (!fuel. gas_event_pad (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
                      (frame_events_rest fuel fr.hfr_source fr.hfr_fn (u with vs_inst_idx := SUC s.vs_inst_idx))
                      u.vs_gas_readings v.vs_gas_readings) /\
                   (u.vs_gas_readings <> [] ==>
                    !k w. step_inst k fr.hfr_source i s = OK w ==>
                      pre = gas_prefix
                        (gas_count_step k fr.hfr_source i s) s.vs_gas_readings) /\
                   (u.vs_gas_readings = [] ==>
                    ?m. pre = s.vs_gas_readings ++ REPLICATE m 0w) /\
                   fmp_handoff_point fr D (p ++ pre) sm1 lo1 fl
                     (DRESTRICT G (COMPL (set i.inst_outputs))) tn1 j b b'
                     (u with vs_inst_idx := SUC s.vs_inst_idx)
                     (v with vs_inst_idx := SUC t0.vs_inst_idx)
             | _ => fmp_handoff_stop_rel D r r')
             (\k. step_inst k fr.hfr_source i s)
             (\k. step_inst k fr.hfr_target i' t0)
End
