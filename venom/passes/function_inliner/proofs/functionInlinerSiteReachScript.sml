Theory functionInlinerSiteReach
Ancestors
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteInv
  functionInlinerSiteGuard functionInlinerDefs functionInlinerContract
  o1PassContract
  o1LowerDloadOccurrence ptrDiscipline contextRawReachable fcgDefs
  venomState list

Definition inliner_cut_safe_window_def:
  inliner_cut_safe_window fn s <=>
    ?bb i j.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      revert_forward_pair bb i j /\ i <= s.vs_inst_idx /\ s.vs_inst_idx <= j /\
      revert_forward_pair
        (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j - i)
End

Theorem inline_site_reach_back:
  !D C C' vs reach callee site_id ist fns ist' lo.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    C' = C with ctx_functions := fns /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access lo C vs ==>
    (!tstk tPG tG ttn tfn ti t.
      guarded_frame_reachable vs C' tstk tPG tG ttn tfn ti t /\
      ~inliner_cut_safe_window tfn t ==>
      ?stk PG G tn fn inst s n a U B HP H sites dyn clone_ids frame frames vmap.
        guarded_frame_reachable vs C stk PG G tn fn inst s /\
        occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
        active_inst fn inst s /\ active_inst tfn ti t /\
        frame.if_fn = fn /\ frame.if_state = s /\
        frame.if_owner = a /\ frame.if_occ = H /\ frame.if_prov = G /\
        frame.if_tvar = tn.t_var /\ vmap = frame.if_var /\
        inl_R lo D tn sites dyn clone_ids (frame::frames) t /\
        s.vs_alloca_next <= t.vs_alloca_next /\
        ttn.t_stor SUBSET tn.t_stor /\ ttn.t_trans SUBSET tn.t_trans /\
        ttn.t_imm SUBSET tn.t_imm /\
        (~MEM ti.inst_opcode [ASSIGN; JMP; PHI] ==>
         inst.inst_opcode = ti.inst_opcode) /\
        (~MEM ti.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==>
         ti.inst_operands =
           MAP (\op. case op of Var v => Var (vmap v) | _ => op)
               inst.inst_operands /\
         !op top.
           MEM op inst.inst_operands /\
           top = (case op of Var v => Var (vmap v) | _ => op) ==>
           op_taint ttn top SUBSET op_taint tn op /\
           (case op_prov G op of
              NONE => op_prov tG top = NONE
            | SOME (b0,z0) =>
                ?b1. op_prov tG top = SOME (b1,z0) /\
                     ((?id. op_prov H op = SOME id /\
                            FLOOKUP sites id = SOME (b0,b1,z0)) \/
                      FLOOKUP dyn (b0,z0) = SOME b1 \/ z0 = 0)) /\
           (op_prov G op = NONE /\ op_taint tn op = {} /\
            (!v. op = Var v ==> ~retpc_var fn v) ==>
            eval_operand top t = eval_operand op s)) /\
        (!writing tops off len.
          (if writing then mem_write_ops ti else mem_read_ops ti) = SOME tops /\
          MEM (off,len)
            ((if writing then source_memory_write_ranges else source_memory_read_ranges)
               ti t) /\ len <> 0 ==>
          ?ops base_off.
            (if writing then mem_write_ops inst else mem_read_ops inst) = SOME ops /\
            tops.iao_ofst = (case ops.iao_ofst of Var v => Var (vmap v) | op => op) /\
            MEM (base_off,len)
              ((if writing then source_memory_write_ranges else source_memory_read_ranges)
                 inst s) /\
            (~rfp_cut_safe_at tfn t ==>
             ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
            (!j. j < len /\ off + j IN ttn.t_mem ==> base_off + j IN tn.t_mem) /\
            (case op_prov G ops.iao_ofst of
               NONE => op_prov tG tops.iao_ofst = NONE /\ off = base_off
             | SOME (b0,z0) =>
                 ?b1. op_prov tG tops.iao_ofst = SOME (b1,z0) /\
                      off + b0 = base_off + b1)) /\
        (!fuel t'.
          ti.inst_opcode <> INVOKE /\ step_inst fuel C' ti t = OK t' /\
          LENGTH t.vs_requests < LENGTH t'.vs_requests ==>
          ?fuel0 s'. inst.inst_opcode <> INVOKE /\
            step_inst fuel0 C inst s = OK s' /\
            LENGTH s.vs_requests < LENGTH s'.vs_requests)) /\
    (!tstk tPG tG ttn tfn ti t.
      guarded_frame_reachable vs C' tstk tPG tG ttn tfn ti t /\
      inliner_cut_safe_window tfn t ==>
      ?stk PG G tn fn inst s sites dyn clone_ids frames
       stk0 PG0 G0 tn0 first t0 bb i j.
        guarded_frame_reachable vs C stk PG G tn fn inst s /\
        guarded_frame_reachable vs C' stk0 PG0 G0 tn0 tfn first t0 /\
        lookup_block t.vs_current_bb tfn.fn_blocks = SOME bb /\
        revert_forward_pair bb i j /\ i <= t.vs_inst_idx /\ t.vs_inst_idx <= j /\
        t0.vs_current_bb = t.vs_current_bb /\ t0.vs_inst_idx = i /\
        rfp_cut_safe_at tfn t0 /\
        (HD frames).if_fn = fn /\ (HD frames).if_state = s /\
        inl_R lo D tn sites dyn clone_ids frames t0 /\
        s.vs_alloca_next <= t0.vs_alloca_next /\
        t0.vs_alloca_next = t.vs_alloca_next) /\
    (!t tt Rt. inliner_guarded_final_taint vs C' t tt Rt ==>
      ?s tn R. inliner_guarded_final_taint vs C s tn R /\
        s.vs_call_ctx.cc_address = t.vs_call_ctx.cc_address /\
        ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
        LENGTH s.vs_returndata = LENGTH t.vs_returndata /\
        (!i. i < LENGTH s.vs_returndata /\ i NOTIN R ==>
             EL i s.vs_returndata = EL i t.vs_returndata) /\
        tt.t_stor SUBSET tn.t_stor /\ tt.t_trans SUBSET tn.t_trans /\
        tt.t_imm SUBSET tn.t_imm /\ Rt SUBSET R)
Proof
  cheat
QED
