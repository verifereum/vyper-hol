Theory o2FrameRunner
Ancestors
  o2MiddleStretchDefs fmpStageRel gasCount gasOracleReplay
  frameContinuationReplay ptrSafeRun arithmetic rich_list
  decodeStopReach ptrDiscipline contextCodegenRel o1LowerDloadShared
  passSimulationDefs venomExecSemantics venomState venomInst finite_map list

fun stop_at_cut result =
  qpat_assum `!D p sm lo fl G tn i b b' s t r.
    Point D p sm lo fl G tn i b b' s t /\ _ ==> ?r'. _`
    (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`,
                 `s`, `t`, result] mp_tac) >>
  impl_tac >- (asm_simp_tac (srw_ss()) [] >> metis_tac[]) >>
  disch_then strip_assume_tac >>
  qpat_assum `!D p r r'. StopRel D r r' ==> EmptyObs D p r r' /\ _`
    (qspec_then `D` (qspec_then `p` (drule_then strip_assume_tac))) >>
  irule runs_rel_at_stopped_block >>
  rename1 `StopRel D _ r'` >> qexistsl_tac [result, `r'`] >> simp[]

fun complete_at_aligned tac =
  simp_tac (srw_ss()) [Abbr `Complete`] >>
  qexists_tac `t.vs_gas_readings` >> simp_tac (srw_ss()) [] >>
  qx_gen_tac `D` >> strip_tac >> tac

fun complete_at_stop result =
  complete_at_aligned
    (qpat_assum `!D p sm lo fl G tn i b b' s t r. _ ==>
                 runs_rel (Obs D (p ++ t.vs_gas_readings)) _ _`
      (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`,
         `b`, `b'`, `s`, `t`, result] mp_tac) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
     simp[Abbr `sa`])

fun non_invoke_step_cases simplify =
  Cases_on `step_inst 0 X (i:instruction) sa` >> simplify >>
  qpat_assum `step_inst 0 X i sa = _` (fn step =>
    let val result = rhs (concl step) in
      sg `!j. step_inst j X i sa = ^result`
      >- (gen_tac >>
          qpat_assum `i.inst_opcode <> INVOKE` (fn ni =>
            mp_tac step >> simp_tac (srw_ss()) [step_inst_non_invoke, ni]))
    end)

fun non_invoke_jump_facts () =
  sg `i.inst_opcode <> RET`
  >- (strip_tac >> qpat_assum `step_inst 0 X i sa = OK u` mp_tac >>
      simp_tac (srw_ss()) [ASSUME ``i.inst_opcode = RET``,
        step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
      BasicProvers.EVERY_CASE_TAC >> simp[]) >>
  sg `~u.vs_halted`
  >- (qpat_assum `step_inst 0 X i sa = OK u` mp_tac >>
      qpat_assum `i.inst_opcode <> INVOKE`
        (fn th => PURE_REWRITE_TAC [MATCH_MP step_inst_non_invoke th]) >>
      disch_then (mp_tac o MATCH_MP
        venomExecProofsTheory.step_inst_base_OK_preserves_halted) >>
      simp[Abbr `sa`])

fun point_requests fact =
  qpat_assum `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t ==>
               Root D /\ LIST_REL _ _ _`
    (fn th => qpat_assum fact (strip_assume_tac o MATCH_MP (SPEC_ALL th)))

fun ordinary_post dead =
  qpat_assum `!D p sm lo fl G tn i b b' s t u.
               Point D p sm lo fl G tn i b b' s t /\ _ ==> ?n v sm1 lo1 j. _`
    (qspecl_then [dead, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`, `u`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[]

fun jump_post dead =
  qpat_assum `!D p sm lo fl G tn i b b' s t u.
               Point D p sm lo fl G tn i b b' s t /\ _ ==> ?v. _`
    (qspecl_then [dead, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`, `u`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[]

Theorem o2_frame_run:
  (!a b. Stack a b <=>
     LIST_REL (\f g. g = f with cf_state :=
       (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) a b) /\
  (!p i G tn s. Reach p i G tn s <=>
     !zs. ?ss. Stack stk ss /\
       frame_reachable F (root with vs_gas_readings := p ++ zs) X ss PG G tn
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
       (?ss. Stack stk ss /\
          frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
            (root with vs_gas_readings := p ++ t.vs_gas_readings)
            X ss PG G tn fn i (Align s t)) /\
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
     ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
     is_terminator i.inst_opcode /\ i.inst_opcode <> RET /\
     step_inst 0 X i (Align s t) = OK u /\ ~u.vs_halted ==>
     ?v. (!k. exec_block k X' b' t = OK v) /\ ~v.vs_halted /\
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
     terminates (exec_block k X' b' t) ==>
     if decode_stop G tn fn s \/ in_revert_forward fn s then
       ?a u. !j. exec_block j X b (Align s t) = Abort a u
     else terminates (step_inst 0 X i (Align s t))) /\
  (* One call, choosing its readings before the dead set. *)
  (!p sm lo fl G tn i b b' s t.
     (?D. Point D p sm lo fl G tn i b b' s t) /\ i.inst_opcode = INVOKE ==>
     ?n t0 i' rs.
       Prefix b' t n t0 0 /\ i'.inst_opcode = INVOKE /\
       get_instruction b' t0.vs_inst_idx = SOME i' /\
       (t.vs_gas_readings = [] ==> rs = []) /\
       !D. Point D p sm lo fl G tn i b b' s t ==>
         runs_rel
           (\r r'. case (r,r') of
             (OK u,OK v) =>
               ?pre sm1 lo1 j tn1.
                 (u.vs_gas_readings <> [] ==>
                  !k w. step_inst k X i (s with vs_gas_readings := rs) = OK w ==>
                    pre = gas_prefix
                      (gas_count_step k X i (s with vs_gas_readings := rs)) rs) /\
                 (u.vs_gas_readings = [] ==>
                  v.vs_gas_readings = [] /\ ?m. pre = rs ++ REPLICATE m 0w) /\
                 Point D (p ++ pre) sm1 lo1 fl
                   (DRESTRICT G (COMPL (set i.inst_outputs))) tn1 j b b'
                   (u with vs_inst_idx := SUC s.vs_inst_idx)
                   (v with vs_inst_idx := SUC t0.vs_inst_idx)
           | _ => StopRel D r r')
           (\k. step_inst k X i (s with vs_gas_readings := rs))
           (\k. step_inst k X' i' t0)) ==>
  !p sm lo G tn i b b' s t.
    ?rs. (t.vs_gas_readings = [] ==> rs = []) /\
      !D. Point D p sm lo fl0 G tn i b b' s t ==>
        runs_rel
          (\r r'. case (r,r') of
            (IntRet ir u, IntRet jr v) =>
              (?ri ss G1 tn1.
                 ri.inst_opcode = RET /\ Stack stk ss /\ active_inst fn ri u /\
                 frame_reachable F (root with vs_gas_readings := p ++ rs)
                   X ss PG G1 tn1 fn ri u /\
                 ld_memory_agree (fmp_ld_sites sm0)
                   (fmp_memory_ceiling eom fl0) tn1.t_mem u.vs_memory v.vs_memory /\
                 ld_shared_agree D u.vs_call_ctx.cc_address tn1 u v) /\
              ir.iret_values = jr.iret_values /\
              ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
              u.vs_returndata = v.vs_returndata
          | _ => StopRel D r r')
          (RunFrom X fn b (s with vs_gas_readings := rs))
          (RunFrom X' fn' b' t)
Proof
  strip_tac >>
  `RunFrom = (\C g b s k. block_run k C g b s)` by simp[FUN_EQ_THM, block_run_def] >>
  pop_assum SUBST_ALL_TAC >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `!C g b s k. block_run k C g b s = _` kall_tac >> simp_tac (srw_ss()) [] >>
  qabbrev_tac `Obs = (\D rs r r'. case (r,r') of
            (IntRet ir u, IntRet jr v) =>
              (?ri ss G1 tn1.
                 ri.inst_opcode = RET /\ Stack stk ss /\ active_inst fn ri u /\
                 frame_reachable F (root with vs_gas_readings := rs)
                   X ss PG G1 tn1 fn ri u /\
                 ld_memory_agree (fmp_ld_sites sm0)
                   (fmp_memory_ceiling eom fl0) tn1.t_mem u.vs_memory v.vs_memory /\
                 ld_shared_agree D u.vs_call_ctx.cc_address tn1 u v) /\
              ir.iret_values = jr.iret_values /\
              ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
              u.vs_returndata = v.vs_returndata
          | _ => StopRel D r r')` >>
  `!D p m r r'. Obs D (p ++ REPLICATE m 0w) r r' /\
        (!ir u. r = IntRet ir u ==> u.vs_gas_readings = []) ==> Obs D p r r'` by
    (rpt gen_tac >> Cases_on `r` >> Cases_on `r'` >>
     simp[Abbr `Obs`] >> rpt strip_tac >>
     drule_all frame_reachable_strip_reading_zeros >>
     qpat_assum `!a b. Stack a b <=> _` (fn th => fs[th]) >> metis_tac[]) >>
  qabbrev_tac `EmptyObs = \D p r r'. Obs D p r r' /\
    (!ir u. r = IntRet ir u ==> u.vs_gas_readings = [])` >>
  `!D p m r r'. EmptyObs D (p ++ REPLICATE m 0w) r r' ==> EmptyObs D p r r'` by
    (simp[Abbr `EmptyObs`] >> metis_tac[]) >>
  `!D p r r'. StopRel D r r' ==>
    EmptyObs D p r r' /\ terminates r /\ terminates r' /\
    (!v. r <> OK v /\ r' <> OK v)` by
    (rpt gen_tac >> Cases_on `r` >> Cases_on `r'` >>
     simp[Abbr `EmptyObs`, Abbr `Obs`, terminates_def]) >>
  `!j C g b s. terminates (block_run j C g b s) ==> terminates (exec_block j C b s)` by
    (rpt gen_tac >> Cases_on `exec_block j C b s` >> simp[block_run_def, terminates_def]) >>
  `!b s n t c. Prefix b s n t c /\
    lookup_block s.vs_current_bb fn'.fn_blocks = SOME b ==>
    t.vs_gas_readings = DROP c s.vs_gas_readings /\
    (!k. block_run k X' fn' b s = block_run k X' fn' b t)` by
    (qpat_assum `!b t n u c. Prefix b t n u c <=> _` (simp o single) >>
     rpt gen_tac >> strip_tac >> conj_tac
     >- (irule frame_prefix_readings >> conj_tac >- fs[EVERY_MEM] >>
         qexistsl_tac [`X'`, `fn'`, `0`] >> simp[]) >>
     gen_tac >> irule frame_continue_target_prefix >> simp[] >> qexists_tac `n` >> simp[]) >>
  `!k d D p sm lo fl G tn i b b' s t.
      Point D p sm lo fl G tn i b b' s t /\ t.vs_gas_readings = [] /\
      d = LENGTH b.bb_instructions - s.vs_inst_idx ==>
      runs_rel_at k (EmptyObs D p)
        (\j. block_run j X fn b (s with vs_gas_readings := []))
        (\j. block_run j X' fn' b' t)` by
    (completeInduct_on `k` >> completeInduct_on `d` >> rpt gen_tac >> strip_tac >>
     qpat_assum `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t <=> _`
       (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
          (strip_assume_tac o MATCH_MP (iffLR (SPEC_ALL th)))) >>
     qabbrev_tac `sa = s with vs_gas_readings := []` >>
     `Align s t = sa /\
      lookup_block sa.vs_current_bb fn.fn_blocks = SOME b /\
      get_instruction b sa.vs_inst_idx = SOME i /\
      (!x y. revert_forward_pair b x y ==> ~(x < sa.vs_inst_idx /\ sa.vs_inst_idx <= y))` by
       fs[Abbr `sa`] >>
     Cases_on `decode_stop G tn fn s \/ in_revert_forward fn s`
     >- (`(decode_stop G tn fn sa \/ in_revert_forward fn sa) <=>
           (decode_stop G tn fn s \/ in_revert_forward fn s)` by
           fs[Abbr `sa`, decode_stop_gas_readings, in_revert_forward_def] >>
         mp_tac (Q.INST [`s` |-> `sa`, `C` |-> `X`] frame_abort_corridor) >>
         impl_tac >- asm_rewrite_tac[] >>
         disch_then strip_assume_tac
         >- (rename1 `!j. exec_block j X b sa = Abort a u` >>
             `!j. block_run j X fn b sa = Abort a u` by simp[block_run_def] >>
             stop_at_cut `Abort a u`) >>
         `!j. ~terminates (exec_block j X' b' t)` by
           (gen_tac >> strip_tac >>
            qpat_assum `!D p sm lo fl G tn i b b' s t k.
                         Point D p sm lo fl G tn i b b' s t /\ _ ==> _`
              (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`,
                           `s`, `t`, `j`] mp_tac) >>
            impl_tac >- simp[] >>
            PURE_ASM_REWRITE_TAC [COND_CLAUSES] >> disch_then strip_assume_tac >>
            qpat_assum `!k. ~terminates (exec_block k X b sa)`
              (qspec_then `0` mp_tac) >>
            qpat_assum `!k. exec_block k X b sa = Abort _ _`
              (qspec_then `0` (PURE_REWRITE_TAC o single)) >>
            simp[terminates_def]) >>
         `~terminates (block_run k X fn b sa) /\ ~terminates (block_run k X' fn' b' t)` by
           (conj_tac
            >- (qpat_assum `!j. ~terminates (exec_block j X b sa)`
                  (qspec_then `k` assume_tac) >>
                strip_tac >>
                qpat_assum `!j C g b s. terminates (block_run j C g b s) ==> _`
                  (drule_then assume_tac) >> fs[])
            >> qpat_assum `!j. ~terminates (exec_block j X' b' t)`
                 (qspec_then `k` assume_tac) >>
            strip_tac >>
            qpat_assum `!j C g b s. terminates (block_run j C g b s) ==> _`
              (drule_then assume_tac) >> fs[]) >>
         simp[runs_rel_at_def]) >>
     Cases_on `i.inst_opcode = INVOKE`
     >- (qpat_assum `!p sm lo fl G tn i b b' s t.
           ((?D. Point D p sm lo fl G tn i b b' s t) /\ _) ==> ?n t0 i' rs. _`
           (qspecl_then [`p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`]
              mp_tac) >>
         impl_tac >- (conj_tac >- (qexists_tac `D` >> asm_rewrite_tac[]) >> asm_rewrite_tac[]) >>
         disch_then (qx_choosel_then [`n`, `t0`, `i'`, `rs`] strip_assume_tac) >>
         `rs = []` by fs[] >>
         pop_assum SUBST_ALL_TAC >>
         `!j. block_run j X' fn' b' t = block_run j X' fn' b' t0` by
           (qpat_assum `!b s n t c. Prefix b s n t c /\ _ ==> _`
              (qspecl_then [`b'`, `t`, `n`, `t0`, `0`] mp_tac) >> simp[]) >>
         qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==> runs_rel _ _ _`
           (qspec_then `D` mp_tac) >>
         impl_tac >- asm_rewrite_tac[] >> disch_then assume_tac >>
         qpat_assum `runs_rel _ _ _`
           (fn th => let val post = hd (#2 (strip_comb (concl th)))
                     in qabbrev_tac `CallPost = ^post` end) >>
         qabbrev_tac `Link = \r r'. CallPost r r' /\
            (!u. r = OK u ==> u.vs_gas_readings = [])` >>
         `runs_rel_at k Link (\j. step_inst j X i sa) (\j. step_inst j X' i' t0)` by
           (`!j u. step_inst j X i sa = OK u ==> u.vs_gas_readings = []` by
              (`sa.vs_gas_readings = []` by simp[Abbr `sa`] >>
               rpt strip_tac >> drule_all step_inst_ok_empty_readings >> simp[]) >>
            qpat_assum `runs_rel CallPost _ _`
              (qspec_then `k` mp_tac o REWRITE_RULE [runs_rel_all_fuels]) >>
            simp[runs_rel_at_def, Abbr `Link`, Abbr `sa`] >>
            metis_tac[]) >>
         mp_tac (Q.INST [`g` |-> `fn`, `g'` |-> `fn'`,
           `C` |-> `X`, `C'` |-> `X'`, `t` |-> `t0`, `rs` |-> `[]`,
           `Result` |-> `(EmptyObs : dead -> 256 word list -> exec_result -> exec_result -> bool) D`]
           frame_exhausted_invoke) >>
         asm_simp_tac (srw_ss()) [Abbr `sa`] >>
         impl_tac
         >- (conj_tac
             >- (rpt gen_tac >> Cases_on `r` >> Cases_on `r'` >>
                 simp[Abbr `Link`, Abbr `CallPost`, PULL_EXISTS] >> metis_tac[]) >>
             conj_tac >- (
             qx_genl_tac [`u`, `v`] >>
             simp_tac (srw_ss()) [Abbr `Link`, Abbr `CallPost`] >> strip_tac >>
             `?m. pre = REPLICATE m 0w` by metis_tac[] >>
             qexists_tac `m` >>
             qpat_x_assum `pre = REPLICATE m 0w` SUBST_ALL_TAC >>
             qabbrev_tac `w = u with vs_inst_idx := SUC s.vs_inst_idx` >>
             qabbrev_tac `z = v with vs_inst_idx := SUC t0.vs_inst_idx` >>
             `w with vs_gas_readings := [] = w /\ z.vs_gas_readings = []` by
               simp[Abbr `w`, Abbr `z`, venom_state_component_equality] >>
             `LENGTH b.bb_instructions - w.vs_inst_idx <
               LENGTH b.bb_instructions - s.vs_inst_idx` by
               (simp[Abbr `w`] >>
                qpat_assum `get_instruction b s.vs_inst_idx = SOME i`
                  (mp_tac o MATCH_MP frame_index_step_decreases) >> simp[]) >>
             qpat_assum `!m. m < d ==> _`
               (qspec_then `LENGTH b.bb_instructions - w.vs_inst_idx` mp_tac) >>
             impl_tac >- asm_rewrite_tac[] >>
             disch_then (qspecl_then [`D`, `p ++ REPLICATE m 0w`, `sm1`, `lo1`, `fl`,
               `DRESTRICT G (COMPL (set i.inst_outputs))`, `tn1`, `j`,
               `b`, `b'`, `w`, `z`] mp_tac) >>
             impl_tac >- asm_rewrite_tac[] >>
             asm_rewrite_tac[]) >> asm_rewrite_tac[]) >>
         simp[]) >>
     non_invoke_step_cases (fs[])
     >- (rename1 `step_inst 0 X i sa = OK u` >>
         Cases_on `is_terminator i.inst_opcode`
         >- (non_invoke_jump_facts () >>
             qpat_assum `!D p sm lo fl G tn i b b' s t u.
                         Point D p sm lo fl G tn i b b' s t /\ _ ==> ?v. _`
               (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`,
                            `s`, `t`, `u`] mp_tac) >>
             impl_tac >- simp[] >> disch_then strip_assume_tac >>
             rename1 `!j. exec_block j X' b' t = OK v` >>
             `!j. block_run j X fn b sa = run_blocks j X fn u` by
               (gen_tac >> irule block_run_terminator >> conj_tac >- simp[] >> qexists_tac `i` >> simp[]) >>
             `!j. block_run j X' fn' b' t = run_blocks j X' fn' v` by simp[block_run_def] >>
             Cases_on `?s1. enters_block fn u s1`
             >- (qpat_x_assum `?s1. enters_block fn u s1` strip_assume_tac >>
                 qpat_assum `!s1. enters_block fn u s1 ==> _` (drule_then strip_assume_tac) >>
                 rename1 `enters_block fn' v tp` >>
                 rename1 `Prefix bt tp n tv 0` >>
                 rename1 `Point D p sm1 lo1 fl1 (entry_prov fn u G)
                            (entry_taint_vars fn u tn) j bs bt s1 tv` >>
                 `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bs` by
                   (qpat_assum `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t <=> _`
                      (fn th => qpat_assum `Point D p sm1 lo1 fl1 _ _ j bs bt s1 tv`
                        (strip_assume_tac o MATCH_MP (iffLR (SPEC_ALL th)))) >> simp[]) >>
                 `!r. run_blocks (SUC r) X fn u = block_run r X fn bs s1` by
                   (qpat_assum `enters_block fn u s1`
                      (strip_assume_tac o MATCH_MP frame_continuation_entry) >> gvs[]) >>
                 `!r. run_blocks (SUC r) X' fn' v = block_run r X' fn' bt tp` by
                   (qpat_assum `enters_block fn' v tp`
                      (strip_assume_tac o MATCH_MP frame_continuation_entry) >> gvs[]) >>
                 `u.vs_gas_readings = []` by
                   (`sa.vs_gas_readings = []` by simp[Abbr `sa`] >>
                    metis_tac[step_inst_ok_empty_readings]) >>
                 `v.vs_gas_readings = []` by
                   (mp_tac (Q.SPECL [`0`, `X'`, `b'`, `t`] (cj 2 gas_count_suffix)) >>
                    simp[gas_count_suffix_def]) >>
                 `s1 with vs_gas_readings := [] = s1 /\ tp.vs_gas_readings = []` by
                   (simp[venom_state_component_equality] >>
                    metis_tac[concretizeLayoutCutSafeTheory.enters_block_readings]) >>
                 `tv.vs_gas_readings = [] /\
                  !r. block_run r X' fn' bt tp = block_run r X' fn' bt tv` by
                   (qpat_assum `!b s n t c. Prefix b s n t c /\ _ ==> _`
                      (qspecl_then [`bt`, `tp`, `n`, `tv`, `0`] mp_tac) >> simp[]) >>
                 Cases_on `k`
                 >- simp[runs_rel_at_def, frameGasEventsTheory.run_blocks_zero_error, terminates_def] >>
                 rename1 `runs_rel_at (SUC k0) _ _ _` >>
                 irule runs_rel_at_suc >>
                 qexistsl_tac [`(\r. block_run r X fn bs s1)`,
                               `(\r. block_run r X' fn' bt tv)`] >>
                 conj_tac >- (BETA_TAC >> asm_rewrite_tac[]) >>
                 qpat_assum `!m. m < SUC k0 ==> _` (qspec_then `k0` mp_tac) >>
                 impl_tac >- simp[] >>
                 disch_then (qspecl_then [`D`, `p`, `sm1`, `lo1`, `fl1`,
                   `entry_prov fn u G`, `entry_taint_vars fn u tn`, `j`,
                   `bs`, `bt`, `s1`, `tv`] mp_tac) >>
                 impl_tac >- asm_rewrite_tac[] >>
                 asm_rewrite_tac[]) >>
             `!j. ~terminates (run_blocks j X fn u) /\ ~terminates (run_blocks j X' fn' v)` by
               (gen_tac >> conj_tac >> strip_tac
                >- (drule frame_continuation_enters >> metis_tac[]) >>
                qpat_assum `(?k. terminates (run_blocks k X' fn' v)) ==> _` mp_tac >>
                impl_tac >- (qexists_tac `j` >> simp[]) >> metis_tac[]) >>
             simp[runs_rel_at_def]) >>
         qpat_assum `!D p sm lo fl G tn i b b' s t u.
                     Point D p sm lo fl G tn i b b' s t /\ _ ==> ?n v sm1 lo1 j. _`
           (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`,
                        `s`, `t`, `u`] mp_tac) >>
         impl_tac >- simp[] >> disch_then strip_assume_tac >>
         rename1 `Prefix b' t n v (if i.inst_opcode = GAS then 1 else 0)` >>
         `v.vs_gas_readings = [] /\ !j. block_run j X' fn' b' t = block_run j X' fn' b' v` by
           (qpat_assum `!b s n t c. Prefix b s n t c /\ _ ==> _`
              (qspecl_then [`b'`, `t`, `n`, `v`, `if i.inst_opcode = GAS then 1 else 0`] mp_tac) >>
            simp[]) >>
         `u.vs_gas_readings = []` by
           (mp_tac (Q.SPECL [`0`, `X`, `i`, `sa`] (cj 1 gas_count_suffix)) >>
            simp[gas_count_suffix_def, Abbr `sa`] >> fs[Abbr `sa`]) >>
         qabbrev_tac `w = u with vs_inst_idx := SUC s.vs_inst_idx` >>
         `w with vs_gas_readings := [] = w` by simp[Abbr `w`, venom_state_component_equality] >>
         `!j. block_run j X fn b sa = block_run j X fn b w` by
           (qx_gen_tac `fuel` >>
            mp_tac (Q.SPECL [`fuel`, `X`, `fn`, `b`, `sa`, `i`, `u`] block_run_step) >>
            simp[Abbr `w`, Abbr `sa`]) >>
         `LENGTH b.bb_instructions - w.vs_inst_idx <
           LENGTH b.bb_instructions - s.vs_inst_idx` by
           (simp[Abbr `w`] >>
            qpat_assum `get_instruction b s.vs_inst_idx = SOME i`
              (mp_tac o MATCH_MP frame_index_step_decreases) >> simp[]) >>
         qabbrev_tac `pre = gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings` >>
         `runs_rel_at k (EmptyObs D (p ++ pre))
            (\j. block_run j X fn b w) (\j. block_run j X' fn' b' v)` by
           (qpat_assum `!m. m < LENGTH b.bb_instructions - s.vs_inst_idx ==> _`
              (qspec_then `LENGTH b.bb_instructions - w.vs_inst_idx` mp_tac) >>
            impl_tac >- asm_rewrite_tac[] >>
            disch_then (qspecl_then [`D`, `p ++ pre`, `sm1`, `lo1`, `fl`,
              `step_prov PG G i u`, `step_taint i (Align s t) u tn`, `j`,
              `b`, `b'`, `w`, `v`] mp_tac) >>
            impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac[]) >>
            asm_rewrite_tac[]) >>
         `pre = REPLICATE (if i.inst_opcode = GAS then 1 else 0) 0w` by
           simp[Abbr `pre`, gas_prefix_def] >>
         asm_rewrite_tac[] >> irule runs_rel_at_mono >>
         qexists_tac `EmptyObs D (p ++ pre)` >> asm_rewrite_tac[])
     >- (rename1 `step_inst 0 X i sa = Halt u` >>
         `!j. block_run j X fn b sa = Halt u` by
           (gen_tac >> simp[block_run_def, Once exec_block_def, step_inst_non_invoke] >>
            gvs[step_inst_non_invoke]) >>
         stop_at_cut `Halt u`)
     >- (rename1 `step_inst 0 X i sa = Abort a u` >>
         `!j. block_run j X fn b sa = Abort a u` by
           (gen_tac >> simp[block_run_def, Once exec_block_def, step_inst_non_invoke] >>
            gvs[step_inst_non_invoke]) >>
         stop_at_cut `Abort a u`)
     >- (rename1 `step_inst 0 X i sa = IntRet ir u` >>
         qpat_assum `!D p sm lo fl G tn i b b' s t ir u.
                     Point D p sm lo fl G tn i b b' s t /\ _ ==> ?jr v. _`
           (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`,
                        `s`, `t`, `ir`, `u`] mp_tac) >>
         impl_tac >- simp[] >>
         qpat_assum `Align s t = sa` (PURE_REWRITE_TAC o single) >>
         disch_then strip_assume_tac >>
         qpat_assum `!p i G tn s. Reach p i G tn s <=> _`
           (fn th => qpat_assum `Reach p i G tn s`
              (qx_choose_then `ret_stk` strip_assume_tac o Q.SPEC `[]` o
               MATCH_MP (iffLR (SPEC_ALL th)))) >>
         `active_inst fn i sa` by
           (qpat_assum `active_inst fn i s` mp_tac >>
            simp_tac (srw_ss()) [Abbr `sa`, active_inst_def]) >>
         qpat_x_assum `u = sa` SUBST_ALL_TAC >>
         irule runs_rel_at_fixed >>
         qexistsl_tac [`IntRet ir sa`, `IntRet jr v`] >>
         simp[block_run_def, terminates_def, Once exec_block_def, Abbr `EmptyObs`,
              Abbr `Obs`] >>
         conj_tac
         >- (qexistsl_tac [`i`, `ret_stk`, `G`, `tn`] >>
             simp[] >>
             qpat_assum `!a b. Stack a b <=> _` (fn th =>
               qpat_assum `Stack stk ret_stk`
                 (assume_tac o REWRITE_RULE [th])) >>
             qpat_assum `frame_reachable F (root with vs_gas_readings := p ++ []) X ret_stk PG G tn fn i _`
               (mp_tac o SIMP_RULE (srw_ss()) []) >>
             simp[Abbr `sa`]) >>
         simp[Abbr `sa`]) >>
     rename1 `step_inst 0 X i sa = Error e` >>
     `!j. ~terminates (exec_block j X' b' t)` by
       (gen_tac >> strip_tac >>
        qpat_assum `!D p sm lo fl G tn i b b' s t k.
                     Point D p sm lo fl G tn i b b' s t /\ _ ==> _`
           (drule_all_then mp_tac) >> gvs[terminates_def]) >>
     `!j. ~terminates (block_run j X' fn' b' t)` by
       (gen_tac >> simp[block_run_def] >>
        qpat_assum `!j. ~terminates (exec_block j X' b' t)`
          (qspec_then `j` mp_tac) >>
        Cases_on `exec_block j X' b' t` >> simp[terminates_def]) >>
     `!j. block_run j X fn b sa = Error e` by
       (gen_tac >> simp[block_run_def, Once exec_block_def]) >>
     simp[runs_rel_at_def, terminates_def]) >>
  `!D p sm lo fl G tn i b b' s t zs.
     Point D p sm lo fl G tn i b b' s t /\ t.vs_gas_readings <> [] ==>
     Point D p sm lo fl G tn i b b' s (t with vs_gas_readings := zs)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t <=> _`
       (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
          (strip_assume_tac o MATCH_MP (iffLR (SPEC_ALL th))) >>
        REWRITE_TAC [th]) >>
     simp[] >> conj_tac
     >- (qpat_assum `!D sm lo fl G tn s t. Frame D sm lo fl G tn s t ==> _`
           (drule_then strip_assume_tac) >>
         qpat_assum `!s t. Align s t = _` (fn th =>
           qpat_assum `!zs. Frame D sm lo fl G tn _ _`
             (qspec_then `zs` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [th])))) >>
     qabbrev_tac `sa = Align s t` >>
     `sa.vs_gas_readings = t.vs_gas_readings` by simp[Abbr `sa`] >>
     mp_tac (Q.INST [`tail` |-> `zs`, `C` |-> `X`, `stk` |-> `ss`, `s` |-> `sa`,
       `Q` |-> `\G tn fn i s. ~decode_stop G tn fn s`]
       frame_reachable_while_replace_reading_tail) >>
     BETA_TAC >> impl_tac >- simp[decode_stop_gas_readings] >>
     disch_then (qx_choose_then `ss1` strip_assume_tac) >>
     conj_tac >- (qexists_tac `ss1` >> conj_tac
     >- (qpat_assum `!a b. Stack a b <=> _` (fn th =>
           qpat_assum `Stack stk ss` (assume_tac o REWRITE_RULE [th])) >>
         drule_all reading_variant_stack_trans >> simp[]) >>
     qunabbrev_tac `sa` >>
     qpat_assum `!s t. Align s t = _` (fn th =>
       qpat_assum `frame_reachable_while F _ _ X ss1 PG G tn fn i _`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [th]))) >> metis_tac[]) >>
  qabbrev_tac `Complete = \p sm lo fl G tn i b b' s t.
    ?rs. (t.vs_gas_readings = [] ==> rs = []) /\
      !D. Point D p sm lo fl G tn i b b' s t ==>
        runs_rel (Obs D (p ++ rs))
          (\j. block_run j X fn b (s with vs_gas_readings := rs))
          (\j. block_run j X' fn' b' t)` >>
  `!p sm lo fl G tn i b b' s t.
     t.vs_gas_readings = [] ==> Complete p sm lo fl G tn i b b' s t` by
    (rpt gen_tac >> strip_tac >> simp_tac (srw_ss()) [Abbr `Complete`] >>
     qexists_tac `[]` >> simp_tac (srw_ss()) [runs_rel_all_fuels] >>
     rpt gen_tac >> strip_tac >> qx_gen_tac `k` >> irule runs_rel_at_mono >>
     qexists_tac `EmptyObs D p` >>
     conj_tac >- simp_tac (srw_ss()) [Abbr `EmptyObs`] >>
     qpat_assum `!k d D p sm lo fl G tn i b b' s t. _ ==> runs_rel_at k (EmptyObs D p) _ _`
       (qspecl_then [`k`, `LENGTH b.bb_instructions - s.vs_inst_idx`, `D`, `p`, `sm`,
         `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  `!p sm lo fl G tn i b b' s t.
     t.vs_gas_readings <> [] /\
     (!j. ~terminates (block_run j X' fn' b' t) /\
          ~terminates (block_run j X' fn' b' (t with vs_gas_readings := []))) ==>
     Complete p sm lo fl G tn i b b' s t` by
    (rpt gen_tac >> strip_tac >>
     simp_tac (srw_ss()) [Abbr `Complete`] >>
     qexists_tac `[]` >> simp_tac (srw_ss()) [runs_rel_all_fuels] >>
     rpt gen_tac >> strip_tac >> qx_gen_tac `k` >>
     `Point D p sm lo fl G tn i b b' s (t with vs_gas_readings := [])` by
       (qpat_assum `!D p sm lo fl G tn i b b' s t zs. _ ==> Point D p sm lo fl G tn i b b' s _`
          (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`,
             `s`, `t`, `[]`] mp_tac) >>
        impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
     qpat_assum `!k d D p sm lo fl G tn i b b' s t. _ ==> runs_rel_at k (EmptyObs D p) _ _`
       (qspecl_then [`k`, `LENGTH b.bb_instructions - s.vs_inst_idx`, `D`, `p`, `sm`,
         `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t with vs_gas_readings := []`] mp_tac) >>
     impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
     simp_tac (srw_ss()) [runs_rel_at_def] >>
     qpat_assum `!j. ~terminates (block_run j X' fn' b' t) /\ _`
       (qspec_then `k` strip_assume_tac) >>
     asm_rewrite_tac[]) >>
  `!D p sm lo fl G tn i b b' s t r.
      Point D p sm lo fl G tn i b b' s t /\ i.inst_opcode <> INVOKE /\
      (if decode_stop G tn fn s \/ in_revert_forward fn s then
         exec_block 0 X b (Align s t) = r
       else step_inst 0 X i (Align s t) = r) /\
      ((?u. r = Halt u) \/ (?a u. r = Abort a u)) /\
      (!j. block_run j X fn b (Align s t) = r) ==>
      runs_rel (Obs D (p ++ t.vs_gas_readings))
        (\j. block_run j X fn b (Align s t)) (\j. block_run j X' fn' b' t)` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!D p sm lo fl G tn i b b' s t r.
                  Point D p sm lo fl G tn i b b' s t /\ _ ==> ?r'. _`
       (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`,
         `s`, `t`, `r`] mp_tac) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
     disch_then (qx_choose_then `r'` strip_assume_tac) >>
     REWRITE_TAC [runs_rel_all_fuels] >> gen_tac >>
     irule runs_rel_at_stopped_block >> qexistsl_tac [`r`, `r'`] >>
     asm_rewrite_tac[] >>
     qpat_assum `!D p r r'. StopRel D r r' ==> EmptyObs D p r r' /\ _`
       (qspecl_then [`D`, `p ++ t.vs_gas_readings`, `r`, `r'`] mp_tac) >>
     asm_rewrite_tac[] >> simp_tac (srw_ss()) [Abbr `EmptyObs`] >> metis_tac[]) >>
  `!D p sm lo fl G tn i b b' s t.
      Point D p sm lo fl G tn i b b' s t /\ i.inst_opcode <> INVOKE /\
      (if decode_stop G tn fn s \/ in_revert_forward fn s then
         !j. ~terminates (exec_block j X b (Align s t))
       else ~terminates (step_inst 0 X i (Align s t))) ==>
      !j. ~terminates (block_run j X' fn' b' t)` by
    (rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
     qpat_assum `!j C g b s. terminates (block_run j C g b s) ==> _`
       (drule_then assume_tac) >>
     qpat_assum `!D p sm lo fl G tn i b b' s t k. Point D p sm lo fl G tn i b b' s t /\ _ ==> _`
       (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`,
         `s`, `t`, `j`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     Cases_on `decode_stop G tn fn s \/ in_revert_forward fn s` >> fs[] >>
     metis_tac[terminates_def]) >>
  `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t ==>
      Root D /\ LIST_REL (request_agree_except D) s.vs_requests t.vs_requests` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t <=> _`
       (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
         (strip_assume_tac o MATCH_MP (iffLR (SPEC_ALL th)))) >>
     qpat_assum `!D sm lo fl G tn s t. Frame D sm lo fl G tn s t ==> _`
       (drule_then strip_assume_tac) >>
     qpat_assum `!s t. Align s t = _` (fn th =>
       qpat_assum `LIST_REL (request_agree_except D) _ _`
         (assume_tac o SIMP_RULE (srw_ss()) [th])) >>
     asm_rewrite_tac[]) >>
  `!D E p sm lo fl G tn i b b' s t.
      Point D p sm lo fl G tn i b b' s t /\ Root E /\
      LIST_REL (request_agree_except E) s.vs_requests t.vs_requests ==>
      Point E p sm lo fl G tn i b b' s t` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t <=> _`
       (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
         (strip_assume_tac o MATCH_MP (iffLR (SPEC_ALL th))) >> REWRITE_TAC [th]) >>
     `Frame E sm lo fl G tn (Align s t) t` by
       (qpat_assum `!D sm lo fl G tn s t. Frame D sm lo fl G tn s t ==> _`
          (drule_then strip_assume_tac) >>
        qpat_assum `!D'. LIST_REL (request_agree_except D') _ _ ==> Frame D' _ _ _ _ _ _ _`
          (qspec_then `E` mp_tac) >>
        impl_tac >- simp[] >> disch_then ACCEPT_TAC) >>
     conj_tac >- asm_rewrite_tac[] >>
     conj_tac >- asm_rewrite_tac[] >>
     metis_tac[]) >>
  `!b t n v m w c d.
      Prefix b t n v c /\ Prefix b t m w d /\
      lookup_block t.vs_current_bb fn'.fn_blocks = SOME b /\
      LENGTH v.vs_requests = LENGTH w.vs_requests ==> v.vs_requests = w.vs_requests` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!b t n u c. Prefix b t n u c <=> _` (fn th =>
       qpat_assum `Prefix b t n v c` (strip_assume_tac o REWRITE_RULE [th]) >>
       qpat_assum `Prefix b t m w d` (strip_assume_tac o REWRITE_RULE [th])) >>
     mp_tac (Q.INST [`C` |-> `X'`, `fn` |-> `fn'`, `k` |-> `0`]
       target_prefix_requests_eq) >>
     impl_tac >- (simp[] >> fs[EVERY_MEM]) >>
     disch_then ACCEPT_TAC) >>
  `!b t n v.
      Prefix b t n v 0 /\ lookup_block t.vs_current_bb fn'.fn_blocks = SOME b ==>
      !k zs. block_run k X' fn' b (t with vs_gas_readings := zs) =
             block_run k X' fn' b (v with vs_gas_readings := zs)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!b t n u c. Prefix b t n u c <=> _` (fn th =>
       qpat_assum `Prefix b t n v 0` (strip_assume_tac o REWRITE_RULE [th])) >>
     rpt gen_tac >> irule frame_continue_target_prefix_read_free >> simp[] >>
     qexists_tac `n` >> simp[] >>
     qpat_assum `LENGTH (FILTER _ _) = 0` (ACCEPT_TAC o REWRITE_RULE [LENGTH_NIL])) >>
  `!l p sm lo fl G tn i b b' s t.
      LENGTH t.vs_gas_readings = l ==> Complete p sm lo fl G tn i b b' s t` by
    (completeInduct_on `l` >>
     `!k d p sm lo fl G tn i b b' s t.
        t.vs_gas_readings <> [] /\ LENGTH t.vs_gas_readings = l /\
        d = LENGTH b.bb_instructions - s.vs_inst_idx /\
        (terminates (block_run k X' fn' b' t) \/
         terminates (block_run k X' fn' b' (t with vs_gas_readings := []))) ==>
        Complete p sm lo fl G tn i b b' s t` by
       (completeInduct_on `k` >> completeInduct_on `d` >> rpt gen_tac >>
        disch_then (map_every assume_tac o CONJUNCTS) >>
        Cases_on `?D. Point D p sm lo fl G tn i b b' s t`
        >- (qpat_x_assum `?D. Point D p sm lo fl G tn i b b' s t`
              (qx_choose_then `D0` assume_tac) >>
            qpat_assum `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t <=> _`
              (fn th => qpat_assum `Point D0 p sm lo fl G tn i b b' s t`
                (strip_assume_tac o MATCH_MP (iffLR (SPEC_ALL th)))) >>
            qabbrev_tac `sa = s with vs_gas_readings := t.vs_gas_readings` >>
            `Align s t = sa /\
             lookup_block sa.vs_current_bb fn.fn_blocks = SOME b /\
             get_instruction b sa.vs_inst_idx = SOME i /\
             (!x y. revert_forward_pair b x y ==> ~(x < sa.vs_inst_idx /\ sa.vs_inst_idx <= y))` by
               fs[Abbr `sa`] >>
            Cases_on `decode_stop G tn fn s \/ in_revert_forward fn s`
            >- (`(decode_stop G tn fn sa \/ in_revert_forward fn sa) <=>
                  (decode_stop G tn fn s \/ in_revert_forward fn s)` by
                  fs[Abbr `sa`, decode_stop_gas_readings, in_revert_forward_def] >>
                mp_tac (Q.INST [`s` |-> `sa`, `C` |-> `X`] frame_abort_corridor) >>
                impl_tac >- asm_rewrite_tac[] >>
                disch_then strip_assume_tac
                >- (rename1 `!j. exec_block j X b sa = Abort a u` >>
                    `!j. block_run j X fn b sa = Abort a u` by simp[block_run_def] >>
                    simp_tac (srw_ss()) [Abbr `Complete`] >>
                    qexists_tac `t.vs_gas_readings` >> simp_tac (srw_ss()) [] >>
                    qx_gen_tac `D` >> strip_tac >>
                    qpat_assum `!D p sm lo fl G tn i b b' s t r. _ ==>
                                   runs_rel (Obs D (p ++ t.vs_gas_readings)) _ _`
                      (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`,
                         `b`, `b'`, `s`, `t`, `Abort a u`] mp_tac) >>
                    impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
                    simp[Abbr `sa`]) >>
                `!j. ~terminates (block_run j X fn b sa)` by
                  (gen_tac >> strip_tac >>
                   qpat_assum `!j C g b s. terminates (block_run j C g b s) ==> _`
                     (drule_then assume_tac) >>
                   qpat_assum `!j. ~terminates (exec_block j X b sa)`
                     (qspec_then `j` mp_tac) >> asm_rewrite_tac[]) >>
                simp_tac (srw_ss()) [Abbr `Complete`] >>
                qexists_tac `t.vs_gas_readings` >> simp_tac (srw_ss()) [] >>
                qx_gen_tac `D` >> strip_tac >>
                qpat_assum `!D p sm lo fl G tn i b b' s t. _ ==> !j. ~terminates (block_run j X' fn' b' t)`
                  (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`] mp_tac) >>
                impl_tac >- asm_rewrite_tac[] >> strip_tac >>
                simp[runs_rel_def, Abbr `sa`]) >>
            qpat_assum `~(decode_stop G tn fn s \/ in_revert_forward fn s)`
              (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
            Cases_on `i.inst_opcode = INVOKE`
            >- (qpat_assum `!p sm lo fl G tn i b b' s t. (?D. Point D p sm lo fl G tn i b b' s t) /\ _ ==> ?n t0 i' rs. _`
                   (qspecl_then [`p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`] mp_tac) >>
                impl_tac >- (conj_tac >- (qexists_tac `D0` >> first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
                disch_then (qx_choosel_then [`n`, `t0`, `i'`, `rs`] strip_assume_tac) >>
                `t0.vs_gas_readings = t.vs_gas_readings /\
                   !j. block_run j X' fn' b' t = block_run j X' fn' b' t0` by
                  (qpat_assum `!b s n t c. Prefix b s n t c /\ _ ==> _`
                     (qspecl_then [`b'`, `t`, `n`, `t0`, `0`] mp_tac) >>
                   impl_tac >- asm_rewrite_tac[] >> simp_tac (srw_ss()) []) >>
                qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==> runs_rel _ _ _`
                  (fn th =>
                    let
                      val (dead, imp) = dest_forall (concl th)
                      val (post :: _) = #2 (strip_comb (snd (dest_imp imp)))
                      val call_post = mk_abs (dead, post)
                    in qabbrev_tac `CallPost = ^call_post` end) >>
                `!D. Point D p sm lo fl G tn i b b' s t ==>
                   runs_rel (CallPost D)
                     (\k. step_inst k X i (s with vs_gas_readings := rs))
                     (\k. step_inst k X' i' t0)` by
                  (simp_tac pure_ss [Abbr `CallPost`] >> BETA_TAC >> first_assum ACCEPT_TAC) >>
                `!r r' D. CallPost D r r' ==>
                  ((?u. r = OK u) <=> (?v. r' = OK v)) /\
                  ((~?u. r = OK u) ==> StopRel D r r')` by
                  (rpt gen_tac >> Cases_on `r` >> Cases_on `r'` >>
                   qpat_assum `!D r r'. StopRel D r r' <=> _`
                     (fn th => simp_tac (srw_ss()) [Abbr `CallPost`, th])) >>
                qabbrev_tac `sx = s with vs_gas_readings := rs` >>
                Cases_on `?Kt v. step_inst Kt X' i' t0 = OK v`
                >- (qpat_x_assum `?Kt v. step_inst Kt X' i' t0 = OK v`
                      (qx_choosel_then [`Kt`, `v`] assume_tac) >>
                    `!D. Point D p sm lo fl G tn i b b' s t ==>
                       runs_rel (CallPost D)
                         (\k. step_inst k X i sx) (\k. step_inst k X' i' t0)` by
                      (simp_tac (srw_ss()) [Abbr `sx`] >>
                       first_assum ACCEPT_TAC) >>
                    `?Ks u. step_inst Ks X i sx = OK u` by
                      (irule runs_rel_call_source_ok >>
                       qexistsl_tac [`CallPost D0`, `\k. step_inst k X' i' t0`, `Kt`, `v`] >>
                       BETA_TAC >> asm_rewrite_tac[] >> conj_tac
                       >- (rpt gen_tac >> strip_tac >>
                           qpat_assum `!r r' D. CallPost D r r' ==> _`
                             (drule_then strip_assume_tac) >> asm_rewrite_tac[]) >>
                       qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==>
                                   runs_rel (CallPost D) (\k. step_inst k X i sx) _`
                         (fn th => qpat_assum `Point D0 p sm lo fl G tn i b b' s t`
                           (ACCEPT_TAC o MATCH_MP (Q.SPEC `D0` th)))) >>
                    `!D. Point D p sm lo fl G tn i b b' s t ==> CallPost D (OK u) (OK v)` by
                      (gen_tac >> strip_tac >>
                       mp_tac (Q.INST [`C` |-> `X`, `C'` |-> `X'`,
                         `m` |-> `Ks`, `n` |-> `Kt`, `s` |-> `sx`, `t` |-> `t0`,
                         `Post` |-> `(CallPost:dead -> exec_result -> exec_result -> bool) D`]
                         runs_rel_call_ok_pair) >>
                       impl_tac >- (asm_rewrite_tac[] >>
                         qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==>
                                    runs_rel (CallPost D) (\k. step_inst k X i sx) _`
                           (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
                             (ACCEPT_TAC o MATCH_MP (Q.SPEC `D` th)))) >>
                        simp_tac (srw_ss()) []) >>
                    `runs_rel (\r r'. r = OK u /\ r' = OK v)
                         (\k. step_inst k X i sx) (\k. step_inst k X' i' t0)` by
                      (mp_tac (Q.INST [`C` |-> `X`, `C'` |-> `X'`,
                         `m` |-> `Ks`, `n` |-> `Kt`, `s` |-> `sx`, `t` |-> `t0`,
                         `Post` |-> `(CallPost:dead -> exec_result -> exec_result -> bool) D0`]
                         runs_rel_call_ok_pair) >>
                       impl_tac >- (asm_rewrite_tac[] >>
                         qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==>
                                    runs_rel (CallPost D) (\k. step_inst k X i sx) _`
                           (fn th => qpat_assum `Point D0 p sm lo fl G tn i b b' s t`
                             (ACCEPT_TAC o MATCH_MP (Q.SPEC `D0` th)))) >>
                        simp_tac (srw_ss()) []) >>
                    qabbrev_tac `w = u with vs_inst_idx := SUC s.vs_inst_idx` >>
                    qabbrev_tac `z = v with vs_inst_idx := SUC t0.vs_inst_idx` >>
                    qabbrev_tac `G1 = DRESTRICT G (COMPL (set i.inst_outputs))` >>
                    Cases_on `u.vs_gas_readings = []`
                    >- (simp_tac (srw_ss()) [Abbr `Complete`] >>
                        qexists_tac `rs` >> conj_tac >- asm_rewrite_tac[] >>
                        qx_gen_tac `D` >> strip_tac >>
                        qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==> CallPost D (OK u) (OK v)`
                          (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
                            (mp_tac o MATCH_MP (Q.SPEC `D` th))) >>
                        simp_tac (srw_ss()) [Abbr `CallPost`, ASSUME ``u.vs_gas_readings = []``] >>
                        disch_then (qx_choosel_then [`pre`, `sm1`, `lo1`, `j`, `tn1`]
                          strip_assume_tac) >>
                        qpat_x_assum `pre = rs ++ REPLICATE m 0w` SUBST_ALL_TAC >>
                        `w with vs_gas_readings := [] = w /\ z.vs_gas_readings = []` by
                          simp[Abbr `w`, Abbr `z`, venom_state_component_equality] >>
                        markerLib.REABBREV_TAC >>
                        simp_tac (srw_ss()) [runs_rel_all_fuels] >>
                        qx_gen_tac `fuel` >> irule runs_rel_at_mono >>
                        qexists_tac `EmptyObs D (p ++ rs)` >>
                        conj_tac >- simp_tac (srw_ss()) [Abbr `EmptyObs`] >>
                        asm_rewrite_tac[] >>
                        qabbrev_tac `OkLink = \r r'. r = OK u /\ r' = OK v` >>
                        mp_tac (Q.INST [`g` |-> `fn`, `g'` |-> `fn'`, `C` |-> `X`,
                          `C'` |-> `X'`, `t` |-> `t0`, `k` |-> `fuel`, `Link` |-> `OkLink`,
                          `Result` |-> `(EmptyObs:dead -> 256 word list -> exec_result -> exec_result -> bool) D`]
                          frame_exhausted_invoke) >>
                        impl_tac
                        >- (asm_rewrite_tac[] >> rpt conj_tac
                            >- (qpat_assum `runs_rel OkLink _ _`
                                 (qspec_then `fuel` mp_tac o REWRITE_RULE [runs_rel_all_fuels]) >>
                                simp_tac (srw_ss()) [Abbr `sx`])
                            >- (simp_tac (srw_ss()) [Abbr `OkLink`, PULL_EXISTS] >>
                                metis_tac[]) >>
                            simp_tac (srw_ss()) [Abbr `OkLink`] >>
                            strip_tac >>
                            qexists_tac `m` >>
                            qpat_assum `!k d D p sm lo fl G tn i b b' s t. _ ==> runs_rel_at k (EmptyObs D p) _ _`
                             (qspecl_then [`fuel`, `LENGTH b.bb_instructions - w.vs_inst_idx`, `D`,
                               `p ++ rs ++ REPLICATE m 0w`, `sm1`, `lo1`, `fl`,
                               `G1`, `tn1`, `j`, `b`, `b'`, `w`, `z`] mp_tac) >>
                            impl_tac >- (conj_tac >- (qpat_assum `Point D (p ++ (rs ++ REPLICATE m 0w)) sm1 lo1 fl G1 tn1 j b b' w z`
                              (ACCEPT_TAC o REWRITE_RULE [APPEND_ASSOC])) >> asm_rewrite_tac[]) >>
                            qpat_assum `w with vs_gas_readings := [] = w` (PURE_ONCE_REWRITE_TAC o single) >>
                            simp_tac (srw_ss()) [Abbr `w`, Abbr `z`]) >>
                        simp_tac (srw_ss()) [Abbr `sx`]) >>
                    qabbrev_tac `pre = gas_prefix (gas_count_step Ks X i sx) rs` >>
                    `!D. Point D p sm lo fl G tn i b b' s t ==>
                       ?sm1 lo1 j tn1. Point D (p ++ pre) sm1 lo1 fl G1 tn1 j b b' w z` by
                      (gen_tac >> strip_tac >>
                       qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==> CallPost D (OK u) (OK v)`
                         (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
                           (mp_tac o MATCH_MP (Q.SPEC `D` th))) >>
                       simp_tac (srw_ss()) [Abbr `CallPost`, ASSUME ``u.vs_gas_readings <> []``] >>
                       disch_then (qx_choosel_then [`pre1`, `sm1`, `lo1`, `j`, `tn1`]
                         strip_assume_tac) >>
                       markerLib.REABBREV_TAC >>
                       qpat_assum `!k w. step_inst k X i sx = OK w ==> pre1 = _`
                         (fn th => qpat_assum `step_inst Ks X i sx = OK u`
                           (assume_tac o MATCH_MP (Q.SPECL [`Ks`, `u`] th))) >>
                       qexistsl_tac [`sm1`, `lo1`, `j`, `tn1`] >>
                       `pre1 = pre` by simp[Abbr `pre`] >>
                       qpat_x_assum `pre1 = pre` SUBST_ALL_TAC >>
                       first_assum ACCEPT_TAC) >>
                    qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==> ?sm1 lo1 j tn1. _`
                      (fn th => qpat_assum `Point D0 p sm lo fl G tn i b b' s t`
                        (qx_choosel_then [`sm1`, `lo1`, `j`, `tn1`] assume_tac o
                         MATCH_MP (Q.SPEC `D0` th))) >>
                    `!D. Point D p sm lo fl G tn i b b' s t ==>
                       Point D (p ++ pre) sm1 lo1 fl G1 tn1 j b b' w z` by
                      (gen_tac >> strip_tac >>
                       point_requests `Point D p sm lo fl G tn i b b' s t` >>
                       qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==> ?sm1 lo1 j tn1. _`
                         (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
                           (qx_choosel_then [`sm2`, `lo2`, `j2`, `tn2`] assume_tac o
                            MATCH_MP (Q.SPEC `D` th))) >>
                       point_requests `Point D (p ++ pre) sm2 lo2 fl G1 tn2 j2 b b' w z` >>
                       qpat_assum `!D E p sm lo fl G tn i b b' s t. _ ==> Point E p sm lo fl G tn i b b' s t`
                         (qspecl_then [`D0`, `D`, `p ++ pre`, `sm1`, `lo1`, `fl`, `G1`,
                           `tn1`, `j`, `b`, `b'`, `w`, `z`] mp_tac) >>
                       impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac[]) >>
                       disch_then ACCEPT_TAC) >>
                    `v.vs_gas_readings = DROP (gas_count_step Kt X' i' t0) t0.vs_gas_readings` by
                      (mp_tac (Q.SPECL [`Kt`, `X'`, `i'`, `t0`] (cj 1 gas_count_suffix)) >>
                       simp[gas_count_suffix_def]) >>
                    `Complete (p ++ pre) sm1 lo1 fl G1 tn1 j b b' w z` by
                      (Cases_on `LENGTH z.vs_gas_readings < l`
                       >- (qpat_assum `!m. m < l ==> _`
                             (qspec_then `LENGTH z.vs_gas_readings` mp_tac) >>
                           impl_tac >- asm_rewrite_tac[] >>
                           disch_then (qspecl_then [`p ++ pre`, `sm1`, `lo1`, `fl`, `G1`,
                             `tn1`, `j`, `b`, `b'`, `w`, `z`] mp_tac) >>
                           simp_tac (srw_ss()) []) >>
                       `gas_count_step Kt X' i' t0 = 0` by
                         (`LENGTH z.vs_gas_readings = l - gas_count_step Kt X' i' t0` by
                            simp[Abbr `z`, LENGTH_DROP] >>
                          `0 < l` by
                            (Cases_on `t.vs_gas_readings` >> fs[]) >>
                          decide_tac) >>
                       `v.vs_gas_readings = t0.vs_gas_readings` by simp[] >>
                       `t0.vs_gas_readings <> [] /\ z.vs_gas_readings <> [] /\
                         LENGTH z.vs_gas_readings = l` by simp[Abbr `z`] >>
                       `!fuel zs. block_run fuel X' fn' b' (t with vs_gas_readings := zs) =
                                  block_run fuel X' fn' b' (t0 with vs_gas_readings := zs)` by
                         (qpat_assum `!b t n v. Prefix b t n v 0 /\ _ ==> _`
                            (qspecl_then [`b'`, `t`, `n`, `t0`] mp_tac) >>
                          impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
                       Q.SUBGOAL_THEN `terminates (block_run k X' fn' b' z) \/
                        terminates (block_run k X' fn' b' (z with vs_gas_readings := []))` ASSUME_TAC
                       >-
                         (mp_tac (Q.INST [`C` |-> `X'`, `g` |-> `fn'`, `s` |-> `t0`,
                            `b` |-> `b'`, `i` |-> `i'`, `n` |-> `Kt`, `u` |-> `v`]
                            frame_invoke_read_free_terminates) >>
                          impl_tac >- asm_rewrite_tac[] >>
                          disch_then (qspec_then `k` mp_tac) >>
                          impl_tac >- (qpat_assum
                            `!j. block_run j X' fn' b' t = block_run j X' fn' b' t0` (fn orig =>
                            qpat_assum `!j zs. block_run j X' fn' b' (t with vs_gas_readings := zs) = _` (fn replay =>
                            qpat_assum
                              `terminates (block_run k X' fn' b' t) \/ terminates (block_run k X' fn' b' (t with vs_gas_readings := []))`
                              (ACCEPT_TAC o REWRITE_RULE [orig, replay])))) >>
                          simp_tac (srw_ss()) [Abbr `z`]) >>
                       `LENGTH b.bb_instructions - w.vs_inst_idx < d` by
                         (simp[Abbr `w`] >>
                          qpat_assum `get_instruction b s.vs_inst_idx = SOME i`
                            (mp_tac o MATCH_MP frame_index_step_decreases) >> simp[]) >>
                       qpat_assum `!m. m < d ==> _`
                         (qspec_then `LENGTH b.bb_instructions - w.vs_inst_idx` mp_tac) >>
                       impl_tac >- asm_rewrite_tac[] >>
                       disch_then (qspecl_then [`p ++ pre`, `sm1`, `lo1`, `fl`, `G1`, `tn1`, `j`,
                         `b`, `b'`, `w`, `z`] mp_tac) >>
                       impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
                    qunabbrev_tac `Complete` >> RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >>
                    qpat_x_assum `?rs. (z.vs_gas_readings = [] ==> rs = []) /\ _`
                      (qx_choose_then `tail` strip_assume_tac) >>
                    qexists_tac `pre ++ tail` >> conj_tac >- asm_rewrite_tac[] >>
                    qx_gen_tac `D` >> strip_tac >>
                    `runs_rel (Obs D (p ++ pre ++ tail))
                       (\k. block_run k X fn b (w with vs_gas_readings := tail))
                       (\k. block_run k X' fn' b' z)` by
                      (qpat_assum `!D. Point D (p ++ pre) sm1 lo1 fl G1 tn1 j b b' w z ==> runs_rel _ _ _`
                         (qspec_then `D` mp_tac) >>
                       impl_tac
                       >- (qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==>
                                           Point D (p ++ pre) sm1 lo1 fl G1 tn1 j b b' w z`
                             (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
                               (ACCEPT_TAC o MATCH_MP (Q.SPEC `D` th)))) >>
                       simp_tac (srw_ss()) [APPEND_ASSOC]) >>
                    qabbrev_tac `OkLink = \r r'. r = OK u /\ r' = OK v` >>
                    qabbrev_tac `ReplayPost = \tail r r'. r = OK (u with vs_gas_readings := tail) /\ r' = OK v` >>
                    `runs_rel (ReplayPost tail)
                       (\k. step_inst k X i (s with vs_gas_readings := pre ++ tail))
                       (\k. step_inst k X' i' t0)` by
                      (mp_tac (Q.INST [`C` |-> `X`, `s` |-> `sx`, `n` |-> `Kt`, `t` |-> `v`,
                         `Target` |-> `\k. step_inst k X' i' t0`,
                         `Post` |-> `OkLink`, `ReplayPost` |-> `ReplayPost`] frame_call_ok_replay) >>
                       CONV_TAC (DEPTH_CONV BETA_CONV) >>
                       impl_tac >- simp[Abbr `OkLink`, Abbr `ReplayPost`] >>
                       disch_then (qx_choose_then `pre1` strip_assume_tac) >>
                       `pre1 = pre` by
                         (`sx.vs_gas_readings = rs` by simp_tac (srw_ss()) [Abbr `sx`] >>
                          qpat_assum `!k u. step_inst k X i sx = OK u ==> pre1 = _`
                            (fn th => qpat_assum `step_inst Ks X i sx = OK u`
                              (mp_tac o MATCH_MP (Q.SPECL [`Ks`, `u`] th))) >>
                          simp_tac (srw_ss()) [Abbr `pre`, ASSUME ``sx.vs_gas_readings = rs``]) >>
                       qpat_x_assum `pre1 = pre` SUBST_ALL_TAC >>
                       qpat_assum `!tail. runs_rel (ReplayPost tail) _ _ /\ _`
                         (qspec_then `tail` mp_tac) >>
                       simp_tac (srw_ss()) [Abbr `sx`]) >>
                    simp_tac (srw_ss()) [APPEND_ASSOC] >>
                    asm_rewrite_tac[] >>
                    irule runs_rel_invoke_continue >>
                    qexistsl_tac [`ReplayPost tail`, `i`, `i'`] >>
                    asm_rewrite_tac[venom_state_accfupds] >>
                    simp_tac (srw_ss()) [Abbr `ReplayPost`, PULL_EXISTS] >>
                    qpat_assum `runs_rel (Obs D (p ++ pre ++ tail)) _ _` mp_tac >>
                    simp_tac (srw_ss()) [Abbr `w`, Abbr `z`, APPEND_ASSOC,
                      venom_state_fupdcanon]) >>
                simp_tac (srw_ss()) [Abbr `Complete`] >>
                qexists_tac `rs` >> conj_tac >- asm_rewrite_tac[] >>
                qx_gen_tac `D` >> strip_tac >>
                `!j. block_run j X fn b (s with vs_gas_readings := rs) =
                     block_run j X fn b sx` by simp_tac (srw_ss()) [Abbr `sx`] >>
                asm_rewrite_tac[] >>
                qabbrev_tac `StopLink = \r r'. (~?u. r = OK u) /\ (~?v. r' = OK v) /\ StopRel D r r'` >>
                irule runs_rel_invoke_continue >>
                qexistsl_tac [`StopLink`, `i`, `i'`] >>
                `get_instruction b sx.vs_inst_idx = SOME i` by simp[Abbr `sx`] >>
                asm_rewrite_tac[] >> conj_tac
                >- (rpt gen_tac >> simp_tac (srw_ss()) [Abbr `StopLink`] >>
                    strip_tac >>
                    qpat_assum `!D p r r'. StopRel D r r' ==> EmptyObs D p r r' /\ _`
                      (fn th => qpat_assum `StopRel D r r'`
                        (mp_tac o CONJUNCT1 o MATCH_MP (Q.SPECL [`D`, `p ++ rs`, `r`, `r'`] th))) >>
                    simp_tac (srw_ss()) [Abbr `EmptyObs`]) >>
                irule runs_rel_strengthen >>
                qexists_tac `CallPost D` >> BETA_TAC >> conj_tac
                >- (qx_genl_tac [`ks`, `kt`] >> simp_tac (srw_ss()) [Abbr `StopLink`] >> strip_tac >>
                    qpat_assum `!r r' D. CallPost D r r' ==> _`
                      (drule_then strip_assume_tac) >>
                    `!v. step_inst kt X' i' t0 <> OK v` by
                      (qx_gen_tac `v` >> strip_tac >>
                       qpat_assum `~(?Kt v. step_inst Kt X' i' t0 = OK v)` (irule o NOT_ELIM) >>
                       qexistsl_tac [`kt`, `v`] >> first_assum ACCEPT_TAC) >>
                    qpat_assum `!v. step_inst kt X' i' t0 <> OK v` mp_tac >>
                    qpat_assum `(?u. step_inst ks X i sx = OK u) <=> _` mp_tac >>
                    qpat_assum `_ ==> StopRel D (step_inst ks X i sx) (step_inst kt X' i' t0)` mp_tac >>
                    POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
                simp_tac (srw_ss()) [Abbr `sx`] >>
                qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==> runs_rel (CallPost D) _ _`
                  (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
                    (ACCEPT_TAC o MATCH_MP (Q.SPEC `D` th)))) >>
            non_invoke_step_cases ALL_TAC
            >- (rename1 `step_inst 0 X i sa = OK u` >>
                Cases_on `is_terminator i.inst_opcode`
                >- (non_invoke_jump_facts () >>
                    `!j. exec_block j X b sa = OK u` by (gen_tac >>
                       CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >> simp[]) >>
                    jump_post `D0` >>
                    disch_then (qx_choose_then `v` strip_assume_tac) >>
                    Cases_on `?s1. enters_block fn u s1`
                    >- (qpat_x_assum `?s1. enters_block fn u s1`
                          (qx_choose_then `s1` assume_tac) >>
                        qpat_x_assum `!s1. enters_block fn u s1 ==> _`
                          (qspec_then `s1` (fn th => qpat_assum `enters_block fn u s1`
                             (qx_choosel_then [`bs`, `bt`, `j`, `tp`, `n`, `tv`, `sm1`, `lo1`, `fl1`]
                                strip_assume_tac o MATCH_MP th))) >>
                        qabbrev_tac `G1 = entry_prov fn u G` >>
                        qabbrev_tac `tn1 = entry_taint_vars fn u tn` >>
                        `!D. Point D p sm lo fl G tn i b b' s t ==>
                             Point D p sm1 lo1 fl1 G1 tn1 j bs bt s1 tv` by
                          (gen_tac >> strip_tac >> jump_post `D` >>
                           disch_then (qx_choose_then `v2` strip_assume_tac) >>
                           `v2 = v` by
                             (qpat_assum `!j. exec_block j X' b' t = OK v2`
                                (qspec_then `0` (fn th =>
                                  qpat_assum `!j. exec_block j X' b' t = OK v`
                                    (qspec_then `0` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o TRANS (SYM th)))))) >>
                           qpat_x_assum `v2 = v` SUBST_ALL_TAC >>
                           qpat_x_assum `!s1. enters_block fn u s1 ==> _`
                             (qspec_then `s1` (fn th => qpat_assum `enters_block fn u s1`
                               (qx_choosel_then [`bs2`, `bt2`, `j2`, `tp2`, `n2`, `tv2`, `sm2`, `lo2`, `fl2`]
                                  strip_assume_tac o MATCH_MP th))) >>
                           `tp2 = tp` by
                             (qpat_assum `enters_block fn' v tp2` mp_tac >>
                              qpat_assum `enters_block fn' v tp` mp_tac >>
                              POP_ASSUM_LIST (K ALL_TAC) >>
                              simp[enters_block_def] >> rpt strip_tac >> gvs[]) >>
                           qpat_x_assum `tp2 = tp` SUBST_ALL_TAC >>
                           `bt2 = bt` by
                             (qpat_assum `lookup_block tp.vs_current_bb fn'.fn_blocks = SOME bt2` (fn th =>
                                qpat_assum `lookup_block tp.vs_current_bb fn'.fn_blocks = SOME bt`
                                  (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o TRANS (SYM th)))) >>
                           qpat_x_assum `bt2 = bt` SUBST_ALL_TAC >>
                           markerLib.REABBREV_TAC >>
                           point_requests `Point D0 p sm1 lo1 fl1 G1 tn1 j bs bt s1 tv` >>
                           point_requests `Point D p sm2 lo2 fl2 G1 tn1 j2 bs2 bt s1 tv2` >>
                           `LENGTH tv.vs_requests = LENGTH tv2.vs_requests` by
                             (qpat_assum `LIST_REL (request_agree_except D0) s1.vs_requests tv.vs_requests`
                                (assume_tac o MATCH_MP LIST_REL_LENGTH) >>
                              qpat_assum `LIST_REL (request_agree_except D) s1.vs_requests tv2.vs_requests`
                                (assume_tac o MATCH_MP LIST_REL_LENGTH) >> decide_tac) >>
                           `tv.vs_requests = tv2.vs_requests` by
                             (qpat_assum `!b t n v m w c d. Prefix b t n v c /\ _ ==> v.vs_requests = w.vs_requests`
                               (qspecl_then [`bt`, `tp`, `n`, `tv`, `n2`, `tv2`, `0`, `0`] mp_tac) >>
                              impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
                           qpat_assum `!D E p sm lo fl G tn i b b' s t. _ ==> Point E p sm lo fl G tn i b b' s t`
                             (qspecl_then [`D0`, `D`, `p`, `sm1`, `lo1`, `fl1`, `G1`, `tn1`,
                                `j`, `bs`, `bt`, `s1`, `tv`] mp_tac) >>
                           impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
                        `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bs` by
                          (qpat_assum `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t <=> _`
                            (fn th => qpat_assum `Point D0 p sm1 lo1 fl1 G1 tn1 j bs bt s1 tv`
                              (strip_assume_tac o MATCH_MP (iffLR (SPEC_ALL th)))) >> first_assum ACCEPT_TAC) >>
                        `u.vs_gas_readings = sa.vs_gas_readings` by
                          (`i.inst_opcode <> GAS` by (strip_tac >> fs[is_terminator_def]) >>
                           `gas_count_step 0 X i sa = 0` by simp[Once gas_count_step_def] >>
                           mp_tac (Q.SPECL [`0`, `X`, `i`, `sa`] (cj 1 gas_count_suffix)) >>
                           simp[gas_count_suffix_def]) >>
                        `!zs. block_run 0 X fn b (s with vs_gas_readings := zs) = Error "out of fuel" /\
                              !j. block_run (SUC j) X fn b (s with vs_gas_readings := zs) =
                                  block_run j X fn bs (s1 with vs_gas_readings := zs)` by
                          (mp_tac (Q.INST [`C` |-> `X`, `s` |-> `sa`, `g` |-> `fn`,
                             `v` |-> `s1`, `b1` |-> `bs`] frame_continue_entry_replay) >>
                           impl_tac >- simp[Abbr `sa`] >>
                           simp_tac (srw_ss()) [Abbr `sa`]) >>
                        `!fuel. run_blocks (SUC fuel) X' fn' v = block_run fuel X' fn' bt tp` by
                          (gen_tac >> irule frame_continuation_entry_at >> asm_rewrite_tac[]) >>
                        `tv.vs_gas_readings = v.vs_gas_readings /\
                         !fuel. block_run fuel X' fn' bt tp = block_run fuel X' fn' bt tv` by
                          (qpat_assum `!b s n t c. Prefix b s n t c /\ _ ==> _`
                            (qspecl_then [`bt`, `tp`, `n`, `tv`, `0`] mp_tac) >>
                           impl_tac >- asm_rewrite_tac[] >>
                           simp[concretizeLayoutCutSafeTheory.enters_block_readings] >>
                           metis_tac[concretizeLayoutCutSafeTheory.enters_block_readings]) >>
                        `Complete p sm1 lo1 fl1 G1 tn1 j bs bt s1 tv` by
                          (`v.vs_gas_readings = DROP (gas_count_block 0 X' b' t) t.vs_gas_readings` by
                             (mp_tac (Q.SPECL [`0`, `X'`, `b'`, `t`] (cj 2 gas_count_suffix)) >>
                              simp[gas_count_suffix_def]) >>
                           Cases_on `LENGTH tv.vs_gas_readings < l`
                           >- (qpat_assum `!m. m < l ==> _` (qspec_then `LENGTH tv.vs_gas_readings` mp_tac) >>
                               impl_tac >- asm_rewrite_tac[] >>
                               disch_then (qspecl_then [`p`, `sm1`, `lo1`, `fl1`, `G1`, `tn1`,
                                 `j`, `bs`, `bt`, `s1`, `tv`] mp_tac) >> simp_tac (srw_ss()) []) >>
                           `v.vs_gas_readings = t.vs_gas_readings` by
                             (`0 < LENGTH t.vs_gas_readings` by
                                (Cases_on `t.vs_gas_readings` >> fs[]) >>
                              `LENGTH tv.vs_gas_readings =
                                 LENGTH t.vs_gas_readings - gas_count_block 0 X' b' t` by
                                (qpat_assum `v.vs_gas_readings = DROP _ _`
                                   (mp_tac o Q.AP_TERM `LENGTH : 256 word list -> num`) >>
                                 simp[LENGTH_DROP]) >>
                              `gas_count_block 0 X' b' t = 0` by decide_tac >>
                              simp[]) >>
                           `!zs. block_run 0 X' fn' b' (t with vs_gas_readings := zs) = Error "out of fuel" /\
                                 !j. block_run (SUC j) X' fn' b' (t with vs_gas_readings := zs) =
                                     block_run j X' fn' bt (tv with vs_gas_readings := zs)` by
                             (mp_tac (Q.INST [`C` |-> `X'`, `s` |-> `t`, `g` |-> `fn'`, `b` |-> `b'`,
                                `u` |-> `v`, `v` |-> `tp`, `b1` |-> `bt`] frame_continue_entry_replay) >>
                              impl_tac >- asm_rewrite_tac[] >>
                              qpat_assum `!b t n v. Prefix b t n v 0 /\ _ ==> _`
                                (qspecl_then [`bt`, `tp`, `n`, `tv`] mp_tac) >>
                              impl_tac >- asm_rewrite_tac[] >> simp[]) >>
                           Cases_on `k`
                           >- fs[block_run_def, frameGasEventsTheory.run_blocks_zero_error, terminates_def] >>
                           rename1 `terminates (block_run (SUC k0) X' fn' b' t) \/ _` >>
                           qpat_assum `!m. m < SUC k0 ==> _` (qspec_then `k0` mp_tac) >>
                           impl_tac >- simp[] >>
                           disch_then (qspecl_then [`LENGTH bs.bb_instructions - s1.vs_inst_idx`,
                             `p`, `sm1`, `lo1`, `fl1`, `G1`, `tn1`, `j`, `bs`, `bt`, `s1`, `tv`] mp_tac) >>
                           impl_tac >- fs[block_run_def] >> disch_then ACCEPT_TAC) >>
                        qunabbrev_tac `Complete` >> RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >>
                        qpat_x_assum `?rs. (tv.vs_gas_readings = [] ==> rs = []) /\ _`
                          (qx_choose_then `rs` strip_assume_tac) >>
                        qexists_tac `rs` >> conj_tac >- asm_rewrite_tac[] >>
                        qx_gen_tac `D` >> strip_tac >>
                        `!fuel. block_run fuel X' fn' b' t = run_blocks fuel X' fn' v` by simp[block_run_def] >>
                        irule runs_rel_suc >>
                        conj_tac >- simp[terminates_def] >>
                        conj_tac >- simp[frameGasEventsTheory.run_blocks_zero_error, terminates_def] >>
                        qexistsl_tac [`(\fuel. block_run fuel X fn bs (s1 with vs_gas_readings := rs))`,
                                      `(\fuel. block_run fuel X' fn' bt tv)`] >>
                        qpat_assum `!D. Point D p sm1 lo1 fl1 G1 tn1 j bs bt s1 tv ==> runs_rel _ _ _`
                          (qspec_then `D` mp_tac) >>
                        impl_tac
                        >- (qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==> _`
                              (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
                                 (ACCEPT_TAC o MATCH_MP (Q.SPEC `D` th)))) >>
                        disch_then assume_tac >> BETA_TAC >> asm_rewrite_tac[]) >>
                    complete_at_aligned
                      (`!fuel. ~terminates (run_blocks fuel X fn u) /\
                                ~terminates (run_blocks fuel X' fn' v)` by
                         (gen_tac >> conj_tac >> strip_tac
                          >- (drule frame_continuation_enters >> metis_tac[]) >>
                          qpat_assum `(?fuel. terminates (run_blocks fuel X' fn' v)) ==> _` mp_tac >>
                          impl_tac >- (qexists_tac `fuel` >> simp[]) >> metis_tac[]) >>
                       `!fuel. block_run fuel X fn b sa = run_blocks fuel X fn u /\
                               block_run fuel X' fn' b' t = run_blocks fuel X' fn' v` by simp[block_run_def] >>
                       simp[runs_rel_def, Abbr `sa`])) >>
                ordinary_post `D0` >>
                disch_then (qx_choosel_then [`n`, `v`, `sm1`, `lo1`, `j`] strip_assume_tac) >>
                qabbrev_tac `c = if i.inst_opcode = GAS then 1 else 0` >>
                qabbrev_tac `pre = gas_prefix c t.vs_gas_readings` >>
                qabbrev_tac `w = u with vs_inst_idx := SUC s.vs_inst_idx` >>
                qabbrev_tac `G1 = step_prov PG G i u` >>
                qabbrev_tac `tn1 = step_taint i (Align s t) u tn` >>
                `!D. Point D p sm lo fl G tn i b b' s t ==>
                     Point D (p ++ pre) sm1 lo1 fl G1 tn1 j b b' w v` by
                  (gen_tac >> strip_tac >> ordinary_post `D` >>
                   disch_then (qx_choosel_then [`n2`, `v2`, `sm2`, `lo2`, `j2`] strip_assume_tac) >>
                   markerLib.REABBREV_TAC >>
                   point_requests `Point D0 (p ++ pre) sm1 lo1 fl G1 tn1 j b b' w v` >>
                   point_requests `Point D (p ++ pre) sm2 lo2 fl G1 tn1 j2 b b' w v2` >>
                   `LENGTH v.vs_requests = LENGTH v2.vs_requests` by
                     (qpat_assum `LIST_REL (request_agree_except D0) w.vs_requests v.vs_requests`
                        (assume_tac o MATCH_MP LIST_REL_LENGTH) >>
                      qpat_assum `LIST_REL (request_agree_except D) w.vs_requests v2.vs_requests`
                        (assume_tac o MATCH_MP LIST_REL_LENGTH) >> decide_tac) >>
                   `v.vs_requests = v2.vs_requests` by
                     (qpat_assum `!b t n v m w c d. Prefix b t n v c /\ _ ==> v.vs_requests = w.vs_requests`
                       (qspecl_then [`b'`, `t`, `n`, `v`, `n2`, `v2`, `c`, `c`] mp_tac) >>
                      impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
                   qpat_assum `!D E p sm lo fl G tn i b b' s t. _ ==> Point E p sm lo fl G tn i b b' s t`
                        (qspecl_then [`D0`, `D`, `p ++ pre`, `sm1`, `lo1`, `fl`, `G1`, `tn1`,
                           `j`, `b`, `b'`, `w`, `v`] mp_tac) >>
                   impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
                `v.vs_gas_readings = DROP c t.vs_gas_readings /\
                 !j. block_run j X' fn' b' t = block_run j X' fn' b' v` by
                  (qpat_assum `!b s n t c. Prefix b s n t c /\ _ ==> _`
                     (qspecl_then [`b'`, `t`, `n`, `v`, `c`] mp_tac) >>
                   impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
                `Complete (p ++ pre) sm1 lo1 fl G1 tn1 j b b' w v` by
                  (Cases_on `i.inst_opcode = GAS`
                   >- (`LENGTH v.vs_gas_readings < l` by
                         (simp[Abbr `c`, LENGTH_DROP] >>
                          Cases_on `t.vs_gas_readings` >> fs[] >> decide_tac) >>
                       qpat_assum `!m. m < l ==> _` (qspec_then `LENGTH v.vs_gas_readings` mp_tac) >>
                       impl_tac >- asm_rewrite_tac[] >>
                       disch_then (qspecl_then [`p ++ pre`, `sm1`, `lo1`, `fl`, `G1`, `tn1`, `j`,
                         `b`, `b'`, `w`, `v`] mp_tac) >> simp_tac (srw_ss()) []) >>
                   `c = 0` by simp[Abbr `c`] >>
                   `!fuel zs. block_run fuel X' fn' b' (t with vs_gas_readings := zs) =
                     block_run fuel X' fn' b' (v with vs_gas_readings := zs)` by
                     (qpat_assum `!b t n v. Prefix b t n v 0 /\ _ ==> _`
                        (qspecl_then [`b'`, `t`, `n`, `v`] mp_tac) >>
                      impl_tac >- (qpat_x_assum `c = 0` SUBST_ALL_TAC >> asm_rewrite_tac[]) >>
                      disch_then ACCEPT_TAC) >>
                   `LENGTH b.bb_instructions - w.vs_inst_idx < d` by
                     (simp[Abbr `w`] >>
                      qpat_assum `get_instruction b s.vs_inst_idx = SOME i`
                        (mp_tac o MATCH_MP frame_index_step_decreases) >> simp[]) >>
                   qpat_assum `!m. m < d ==> _` (qspec_then `LENGTH b.bb_instructions - w.vs_inst_idx` mp_tac) >>
                   impl_tac >- asm_rewrite_tac[] >>
                   disch_then (qspecl_then [`p ++ pre`, `sm1`, `lo1`, `fl`, `G1`, `tn1`, `j`,
                     `b`, `b'`, `w`, `v`] mp_tac) >>
                   impl_tac >-
                     (qpat_x_assum `c = 0` SUBST_ALL_TAC >>
                      qpat_assum `v.vs_gas_readings = DROP 0 t.vs_gas_readings`
                        (PURE_REWRITE_TAC o single o REWRITE_RULE [DROP_0]) >>
                      qpat_assum `!fuel. block_run fuel X' fn' b' t = _`
                        (PURE_REWRITE_TAC o single o GSYM) >>
                      qpat_assum `!fuel zs. block_run fuel X' fn' b' (t with vs_gas_readings := zs) = _`
                        (PURE_REWRITE_TAC o single o GSYM) >>
                      asm_rewrite_tac[]) >>
                   disch_then ACCEPT_TAC) >>
                qunabbrev_tac `Complete` >> RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >>
                qpat_x_assum `?rs. (v.vs_gas_readings = [] ==> rs = []) /\ _`
                  (qx_choose_then `tail` strip_assume_tac) >>
                qexists_tac `pre ++ tail` >> conj_tac >- asm_rewrite_tac[] >>
                qx_gen_tac `D` >> strip_tac >>
                qpat_assum `!D. Point D (p ++ pre) sm1 lo1 fl G1 tn1 j b b' w v ==> runs_rel _ _ _`
                  (qspec_then `D` mp_tac) >>
                impl_tac
                >- (qpat_assum `!D. Point D p sm lo fl G tn i b b' s t ==> _`
                      (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
                        (ACCEPT_TAC o MATCH_MP (Q.SPEC `D` th)))) >>
                `!fuel. block_run fuel X fn b (s with vs_gas_readings := pre ++ tail) =
                         block_run fuel X fn b (w with vs_gas_readings := tail)` by
                  (mp_tac (Q.INST [`C` |-> `X`, `s` |-> `sa`, `g` |-> `fn`]
                     frame_step_continue_replay) >>
                   impl_tac >- simp[Abbr `pre`, Abbr `c`, Abbr `sa`] >>
                   disch_then (qspec_then `tail` mp_tac) >>
                   simp_tac (srw_ss()) [Abbr `w`, Abbr `sa`, venom_state_component_equality]) >>
                PURE_ASM_REWRITE_TAC [APPEND_ASSOC] >> disch_then ACCEPT_TAC)
            >- (rename1 `step_inst 0 X i sa = Halt u` >>
                `!j. block_run j X fn b sa = Halt u` by
                  (gen_tac >> simp[block_run_def, Once exec_block_def]) >>
                simp_tac (srw_ss()) [Abbr `Complete`] >>
                qexists_tac `t.vs_gas_readings` >> simp_tac (srw_ss()) [] >>
                qx_gen_tac `D` >> strip_tac >>
                qpat_assum `!D p sm lo fl G tn i b b' s t r. _ ==>
                               runs_rel (Obs D (p ++ t.vs_gas_readings)) _ _`
                  (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`,
                     `b`, `b'`, `s`, `t`, `Halt u`] mp_tac) >>
                impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
                simp[Abbr `sa`])
            >- (rename1 `step_inst 0 X i sa = Abort a u` >>
                `!j. block_run j X fn b sa = Abort a u` by
                  (gen_tac >> simp[block_run_def, Once exec_block_def]) >>
                simp_tac (srw_ss()) [Abbr `Complete`] >>
                qexists_tac `t.vs_gas_readings` >> simp_tac (srw_ss()) [] >>
                qx_gen_tac `D` >> strip_tac >>
                qpat_assum `!D p sm lo fl G tn i b b' s t r. _ ==>
                               runs_rel (Obs D (p ++ t.vs_gas_readings)) _ _`
                  (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`,
                     `b`, `b'`, `s`, `t`, `Abort a u`] mp_tac) >>
                impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
                qpat_assum `Align s t = sa` (PURE_REWRITE_TAC o single) >>
                qpat_assum `Abbrev (sa = _)`
                  (PURE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
                disch_then ACCEPT_TAC)
            >- (rename1 `step_inst 0 X i sa = IntRet ir u` >>
                simp_tac (srw_ss()) [Abbr `Complete`] >>
                qexists_tac `t.vs_gas_readings` >> simp_tac (srw_ss()) [] >>
                qx_gen_tac `D` >> strip_tac >>
                qpat_assum `!D p sm lo fl G tn i b b' s t ir u.
                               Point D p sm lo fl G tn i b b' s t /\ _ ==> ?jr v. _`
                     (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`,
                       `s`, `t`, `ir`, `u`] mp_tac) >>
                   impl_tac >- asm_rewrite_tac[] >>
                   qpat_assum `Align s t = sa` (PURE_REWRITE_TAC o single) >>
                   disch_then (qx_choosel_then [`jr`, `v`] strip_assume_tac) >>
                   qpat_x_assum `u = sa` SUBST_ALL_TAC >>
                   `!j. block_run j X fn b sa = IntRet ir sa` by
                     (gen_tac >> simp[block_run_def, Once exec_block_def]) >>
                   `!j. block_run j X' fn' b' t = IntRet jr v` by simp[block_run_def] >>
                   qpat_assum `!p i G tn s. Reach p i G tn s <=> _`
                     (fn th => qpat_assum `Reach p i G tn s`
                       (qx_choose_then `ret_stk` strip_assume_tac o Q.SPEC `t.vs_gas_readings` o
                        MATCH_MP (iffLR (SPEC_ALL th)))) >>
                   `active_inst fn i sa` by
                     (qpat_assum `active_inst fn i s` mp_tac >>
                      simp_tac (srw_ss()) [Abbr `sa`, active_inst_def]) >>
                   qpat_assum `Abbrev (sa = _)`
                     (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
                   REWRITE_TAC [runs_rel_all_fuels] >> gen_tac >>
                   irule runs_rel_at_fixed >>
                   qexistsl_tac [`IntRet ir sa`, `IntRet jr v`] >>
                   asm_rewrite_tac[] >>
                   simp_tac (srw_ss()) [Abbr `Obs`, terminates_def] >>
                   asm_rewrite_tac[] >>
                   qexistsl_tac [`i`, `ret_stk`, `G`, `tn`] >>
                   qpat_assum `!a b. Stack a b <=> _` (fn th =>
                     qpat_assum `Stack stk ret_stk` (assume_tac o REWRITE_RULE [th])) >>
                   asm_rewrite_tac[] >>
                   qpat_assum `Abbrev (sa = _)`
                     (PURE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
                   first_assum ACCEPT_TAC) >>
            rename1 `step_inst 0 X i sa = Error e` >>
            `!j. block_run j X fn b sa = Error e` by
              (gen_tac >> simp[block_run_def, Once exec_block_def]) >>
            simp_tac (srw_ss()) [Abbr `Complete`] >>
            qexists_tac `t.vs_gas_readings` >> simp_tac (srw_ss()) [] >>
            qx_gen_tac `D` >> strip_tac >>
            qpat_assum `!D p sm lo fl G tn i b b' s t. _ ==> !j. ~terminates (block_run j X' fn' b' t)`
              (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`] mp_tac) >>
            impl_tac >- (asm_rewrite_tac[terminates_def] >> simp[]) >> strip_tac >>
            `!j. ~terminates (block_run j X fn b sa)` by simp[terminates_def] >>
            simp[runs_rel_def, Abbr `sa`])
        >> simp_tac (srw_ss()) [Abbr `Complete`] >>
        qexists_tac `[]` >> simp_tac (srw_ss()) [] >> qx_gen_tac `D` >> strip_tac >>
        qpat_assum `~(?x. Point x p sm lo fl G tn i b b' s t)`
          (fn no => qpat_assum `Point D p sm lo fl G tn i b b' s t`
            (CONTR_TAC o MP (NOT_ELIM no) o
             (fn yes => EXISTS (dest_neg (concl no), ``D:dead``) yes)))) >>
     rpt gen_tac >> strip_tac >>
     Cases_on `t.vs_gas_readings = []` >- metis_tac[] >>
     Cases_on `?k. terminates (block_run k X' fn' b' t) \/
                  terminates (block_run k X' fn' b' (t with vs_gas_readings := []))`
     >- (pop_assum (qx_choose_then `k` assume_tac) >>
         qpat_assum `!k d p sm lo fl G tn i b b' s t. _ ==> Complete p sm lo fl G tn i b b' s t`
           (qspecl_then [`k`, `LENGTH b.bb_instructions - s.vs_inst_idx`, `p`, `sm`,
              `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`] mp_tac) >>
         impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
     metis_tac[]) >>
  rpt gen_tac >>
  qpat_assum `!l p sm lo fl G tn i b b' s t. _ ==> Complete p sm lo fl G tn i b b' s t`
    (qspecl_then [`LENGTH t.vs_gas_readings`, `p`, `sm`, `lo`, `fl0`, `G`, `tn`,
       `i`, `b`, `b'`, `s`, `t`] mp_tac) >>
  simp_tac (srw_ss()) [Abbr `Complete`, Abbr `Obs`]
QED
