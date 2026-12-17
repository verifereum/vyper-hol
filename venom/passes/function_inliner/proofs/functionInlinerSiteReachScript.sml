Theory functionInlinerSiteReach
Ancestors
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteInv
  functionInlinerSiteGuard functionInlinerDefs functionInlinerContract
  o1PassContract
  o1LowerDloadOccurrence ptrDiscipline contextRawReachable fcgDefs
  functionInlinerSiteReachHalt functionInlinerSiteReachHaltInputs
  functionInlinerSiteReachEffectInputs functionInlinerSiteReachEffects
  functionInlinerSiteReachGuardedPrefix functionInlinerSiteReachPrefix
  functionInlinerSiteReachEndpoint functionInlinerSiteReachIdentity functionInlinerSiteReachRewrite
  functionInlinerSiteReachTargetShape functionInlinerSiteReachSync
  oracleExecProps venomState venomInst venomWf list arithmetic

(* Requests are observed at the executing instruction, with no premise about
   the fetch after it. Only the five external operations can grow the list. *)
Theorem reach_aligned_request[local]:
  inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  t.rc_inst.inst_opcode <> INVOKE /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  LENGTH t.rc_state.vs_requests < LENGTH tp.vs_requests ==>
  ?fuel0 sp. s.rc_inst.inst_opcode <> INVOKE /\
    step_inst fuel0 C s.rc_inst s.rc_state = OK sp /\
    LENGTH s.rc_state.vs_requests < LENGTH sp.vs_requests
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM t.rc_inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]` by
    (CCONTR_TAC >> fs[MEM] >>
     drule_all_then strip_assume_tac step_inst_noninvoke_oracle >> fs[]) >>
  drule_all_then strip_assume_tac inl_reach_aligned_effect_inputs >>
  `inliner_guarded_taint D C vs` by fs[inliner_guarded_site_inv_def] >>
  drule_all_then strip_assume_tac inl_reach_effect_request >>
  qexistsl_tac [`0`, `sp`] >> simp[]
QED

Theorem reach_aligned_final[local]:
  inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  t.rc_inst.inst_opcode <> INVOKE /\
  step_inst fuel C' t.rc_inst t.rc_state = Halt h ==>
  ?sh tn R. inliner_guarded_final_taint vs C sh tn R /\
    sh.vs_call_ctx.cc_address = h.vs_call_ctx.cc_address /\
    ld_shared_agree D sh.vs_call_ctx.cc_address tn sh h /\
    LENGTH sh.vs_returndata = LENGTH h.vs_returndata /\
    (!k. k < LENGTH sh.vs_returndata /\ k NOTIN R ==>
         EL k sh.vs_returndata = EL k h.vs_returndata) /\
    inl_reach_shared_taint tn (step_taint t.rc_inst t.rc_state h t.rc_taint) /\
    ret_taint t.rc_taint t.rc_inst t.rc_state SUBSET R
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_reach_aligned_halt_inputs >>
  drule_all inl_reach_halt_project >> disch_then ACCEPT_TAC
QED

Theorem inline_site_reach_back:
  !D C C' vs reach callee site_id ist fns ist' lo.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    C' = C with ctx_functions := fns /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access lo C vs ==>
    (!tstk tPG tG ttn tfn ti t.
      inliner_checked_reachable vs C' tstk tPG tG ttn tfn ti t /\
      inliner_headroom_at C' t /\ ~inliner_cut_safe_window tfn t ==>
      ?stk PG G tn fn inst s sites dyn clone_ids frame frames vmap.
        guarded_frame_reachable vs C stk PG G tn fn inst s /\
        inliner_checked_reachable vs C stk PG G tn fn inst s /\
        inliner_headroom_at C s /\
        (~cut_safe_decode_stop tG ttn tfn t ==> ~cut_safe_decode_stop G tn fn s) /\
        active_inst fn inst s /\ active_inst tfn ti t /\
        frame.if_fn = fn /\ frame.if_state = s /\
        frame.if_prov = G /\
        frame.if_tvar = tn.t_var /\ vmap = frame.if_var /\
        inl_R lo D tn sites dyn clone_ids (frame::frames) t /\
        s.vs_alloca_next <= t.vs_alloca_next /\
        ttn.t_stor SUBSET tn.t_stor /\ ttn.t_trans SUBSET tn.t_trans /\
        ttn.t_imm SUBSET tn.t_imm /\
        (~MEM ti.inst_opcode [ASSIGN; JMP; PHI] ==>
         inst.inst_opcode = ti.inst_opcode) /\
        (!u. MEM (Var u) ti.inst_operands /\ ti.inst_opcode <> ASSIGN ==>
          ?v. MEM (Var v) inst.inst_operands /\ vmap v = u /\
              op_taint ttn (Var u) SUBSET op_taint tn (Var v)) /\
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
                     (case op_prov frame.if_occ op of
                        SOME id => FLOOKUP sites id = SOME (b0,b1,z0)
                      | NONE => FLOOKUP dyn (b0,z0) = SOME b1 \/ z0 = 0)) /\
           (op_prov G op = NONE /\ op_taint tn op = {} /\
            (!v. op = Var v ==> ~retpc_var fn v) ==>
            eval_operand top t = eval_operand op s)) /\
        (!u v b0 z0.
          MEM (Var u) inst.inst_operands /\ MEM (Var v) inst.inst_operands /\
          op_prov G (Var u) = SOME (b0,z0) /\ op_prov G (Var v) = SOME (b0,z0) /\
          0 < z0 /\ MEM ti.inst_opcode [LT; GT; EQ] ==>
          op_prov tG (Var (vmap u)) = op_prov tG (Var (vmap v))) /\
        (!writing tops off len.
          ~cut_safe_decode_stop tG ttn tfn t /\
          (~in_revert_forward tfn t \/ ~rfp_cut_safe_at tfn t) /\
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
            (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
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
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  drule_all inl_site_layout >> strip_tac
  >- (`C' = C` by simp[venom_context_component_equality] >>
      qspecl_then [`D`,`C`,`vs`,`ist`,`lo`] mp_tac inl_reach_identity >>
      simp[] >> strip_tac >> simp[] >>
      rpt gen_tac >> strip_tac >> first_x_assum drule >> simp[]) >>
  `inl_site_layout C C' site_id ist ist' site` by metis_tac[] >>
  `?lbl. fn_entry_label site.site_callee = SOME lbl` by
    metis_tac[inliner_site_callee_entry_label] >>
  pop_assum strip_assume_tac >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by
    (strip_tac >> drule_all functionInlinerSiteShapeTheory.inline_at_site_has_dalloca >> simp[]) >>
  `!xs ps P u f j x. inliner_checked_reachable vs C' xs ps P u f j x ==>
      inl_reach_prefix vs C C' lo D site
        <|rc_stack := xs; rc_params := ps; rc_prov := P; rc_taint := u;
          rc_fn := f; rc_inst := j; rc_state := x|>` by
    (rpt strip_tac >> irule inl_reach_prefix_covered >> metis_tac[]) >>
  qpat_x_assum `C' = C with ctx_functions := fns` kall_tac >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qabbrev_tac `q = <|rc_stack := tstk; rc_params := tPG; rc_prov := tG; rc_taint := ttn;
                         rc_fn := tfn; rc_inst := ti; rc_state := t|>` >>
      `inl_reach_prefix vs C C' lo D site q /\ inl_reach_guarded vs C' q /\
       inliner_headroom_at C' q.rc_state` by
        (simp[Abbr `q`, inl_reach_guarded_def] >>
         metis_tac[inliner_checked_reachable_guarded]) >>
      qhdtm_x_assum `inl_reach_prefix` (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_def])
      >- (qhdtm_x_assum `inl_reach_prefix_aligned`
            (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_aligned_def]) >>
          drule_all_then assume_tac inl_reach_aligned_headroom >>
          `!fuel p. q.rc_inst.inst_opcode <> INVOKE /\ step_inst fuel C' q.rc_inst q.rc_state = OK p /\
              LENGTH q.rc_state.vs_requests < LENGTH p.vs_requests ==>
              ?fuel0 sp. s.rc_inst.inst_opcode <> INVOKE /\ step_inst fuel0 C s.rc_inst s.rc_state = OK sp /\
                 LENGTH s.rc_state.vs_requests < LENGTH sp.vs_requests` by metis_tac[reach_aligned_request] >>
          drule_all inl_reach_aligned_observe >> simp[Abbr `q`])
      >- (drule_all inl_reach_prefix_copy_kind >> disch_then assume_tac >>
          qhdtm_x_assum `inl_reach_prefix_copies`
            (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_copies_def]) >>
          qabbrev_tac `view = inl_reach_copy_view k cf.cf_inst.inst_outputs g` >>
          `inl_reach_guarded vs C s /\ inl_reach_active s /\
           inliner_checked_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
             s.rc_fn s.rc_inst s.rc_state /\
           w.rw_frame.if_fn = s.rc_fn /\ w.rw_frame.if_state = s.rc_state /\
           w.rw_frame.if_prov = s.rc_prov /\ w.rw_frame.if_tvar = s.rc_taint.t_var` by
             fs[inl_reach_aligned_def,inl_site_boundary_def] >>
          Q.SUBGOAL_THEN `q.rc_inst.inst_opcode = ASSIGN \/
           q.rc_inst.inst_opcode = JMP /\ ?l. q.rc_inst.inst_operands = [Label l]` assume_tac
          >- metis_tac[] >>
          `inliner_headroom_at C s.rc_state` by
            (drule_all inl_reach_headroom_from_relation >> simp[]) >>
          `~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state` by
            (fs[inl_reach_guarded_def] >> drule_then assume_tac guarded_frame_reachable_plain >>
             drule inliner_nonwindow_checked_reach >>
             fs[decodeAbortDefsTheory.pure_decode_opcode_def,
                decodeAbortDefsTheory.operand_only_opcode_def]) >>
          drule_all inl_reach_synthetic_observe >>
          disch_then (qspec_then `C'` (MAP_EVERY assume_tac o CONJUNCTS)) >>
          qexistsl_tac [`s.rc_stack`,`s.rc_params`,`s.rc_prov`,`s.rc_taint`,`s.rc_fn`,`s.rc_inst`,`s.rc_state`,
            `w.rw_sites`,`w.rw_dyn`,`inl_site_clone_ids site`,`w.rw_frame`,`[view]`,`w.rw_frame.if_var`] >>
          gvs[Abbr `q`,MEM] >> metis_tac[prim_recTheory.LESS_REFL]) >>
      fs[inliner_cut_safe_window_def,Abbr `q`]) >>
  rpt gen_tac >>
  disch_then (strip_assume_tac o REWRITE_RULE[inliner_guarded_final_taint_def]) >>
  qabbrev_tac `q = <|rc_stack := stk; rc_params := PG; rc_prov := G; rc_taint := tn;
                       rc_fn := fn; rc_inst := inst; rc_state := s|>` >>
  `inl_reach_prefix vs C C' lo D site q /\ inl_reach_guarded vs C' q /\
   inliner_headroom_at C' q.rc_state` by
    (simp[Abbr `q`, inl_reach_guarded_def] >>
     metis_tac[inliner_checked_reachable_guarded]) >>
  `EVERY wf_function C.ctx_functions` by metis_tac[functionInlinerSiteShapeTheory.inliner_shape_context_functions] >>
  drule_all inl_reach_guarded_target_shape >> strip_tac >>
  `q.rc_inst.inst_opcode <> INVOKE /\ step_inst fuel C' q.rc_inst q.rc_state = Halt t` by simp[Abbr `q`] >>
  `inl_reach_prefix_aligned vs C C' lo D site q` by
    (irule inl_reach_prefix_control_aligned >> simp[] >> metis_tac[]) >>
  qhdtm_x_assum `inl_reach_prefix_aligned` (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_aligned_def]) >>
  drule_all_then assume_tac inl_reach_aligned_headroom >>
  drule_all reach_aligned_final >>
  simp[Abbr `q`,inl_reach_shared_taint_def,CONJ_ASSOC]
QED
