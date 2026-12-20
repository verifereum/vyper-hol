Theory o2FrameRunner
Ancestors
  midRu45Padding gasEventsFuel gasEvents frameReadFreeReplay decodeAbortBlock
  frameReachableGasReplay dftGasFromListRestore stateEquiv instIdxIndep
  o2RunStackEvents gasEventPadding o2FrameRunnerStatement
  o2MiddleStretchDefs fmpStageRel gasCount gasOracleReplay
  frameContinuationReplay ptrSafeRun arithmetic rich_list
  decodeStopReach ptrDiscipline contextCodegenRel o1LowerDloadShared
  passSimulationDefs venomExecSemantics venomState venomInst finite_map list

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

fun ordinary_post dead =
  qpat_assum `!D p sm lo fl G tn i b b' s t u.
               Point D p sm lo fl G tn i b b' s t /\ _ ==> ?n v sm1 lo1 j. _`
    (qspecl_then [dead, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`, `u`] mp_tac) >>
  impl_tac >- (qpat_assum `Abbrev (sa = _)`
    (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >> simp[])

Theorem frame_filling_extend:
  (gs = p ++ (src : 256 word list) \/ src = [] /\ isPREFIX gs p /\
    EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
  (src = pre ++ tail \/ tail = [] /\ ?m. pre = src ++ REPLICATE m 0w) ==>
  gs = (p ++ pre) ++ tail \/ tail = [] /\ isPREFIX gs (p ++ pre) /\
    EVERY ($= 0w) (DROP (LENGTH gs) (p ++ pre))
Proof
  simp[IS_PREFIX_APPEND] >> strip_tac >> gvs[DROP_LENGTH_APPEND,APPEND_ASSOC,EVERY_REPLICATE] >>
  simp[DROP_APPEND,EVERY_APPEND,EVERY_REPLICATE,DROP_LENGTH_TOO_LONG]
QED

Theorem frame_gas_link_step:
  (!del C fn gs p s t b i u v.
     frame_gas_link del C fn gs p s t /\
     (!e. FST e = fn.fn_name ==> ~del e) /\
     lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
     get_instruction b s.vs_inst_idx = SOME i /\
     i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
     step_inst 0 C i s = OK u /\
     v.vs_gas_readings =
       DROP (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings ==>
     frame_gas_link del C fn gs
       (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings)
       (u with vs_inst_idx := SUC s.vs_inst_idx) v) /\
  (!del C fn gs p s t b i u s1 t1.
     frame_gas_link del C fn gs p s t /\
     lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
     get_instruction b s.vs_inst_idx = SOME i /\
     is_terminator i.inst_opcode /\ i.inst_opcode <> RET /\
     step_inst 0 C i s = OK u /\ ~u.vs_halted /\ enters_block fn u s1 /\
     t1.vs_gas_readings = t.vs_gas_readings ==>
     frame_gas_link del C fn gs p s1 t1)
Proof
  conj_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS)
  >- (qpat_x_assum `frame_gas_link _ _ _ _ _ _ _`
        ((map_every assume_tac o CONJUNCTS) o REWRITE_RULE [frame_gas_link_def]) >>
      qabbrev_tac `c = if i.inst_opcode = GAS then 1 else 0` >>
      `!fuel. step_inst fuel C i s = OK u` by metis_tac[step_inst_non_invoke] >>
      `u.vs_gas_readings = DROP c s.vs_gas_readings` by
        (mp_tac (Q.SPECL [`0`,`C`,`i`,`s`] (cj 1 gas_count_suffix)) >>
         simp[gas_count_suffix_def,Once gas_count_step_def,Abbr `c`]) >>
      `!fuel. frame_events_rest fuel C fn s =
         gas_events_step fuel C fn.fn_name i s ++
         frame_events_rest fuel C fn (u with vs_inst_idx := SUC s.vs_inst_idx)` by
        (gen_tac >> mp_tac (Q.INST [`n` |-> `fuel`,`ctx` |-> `C`,
          `func` |-> `fn`,`inst` |-> `i`,`bb` |-> `b`,`s` |-> `s`,`u` |-> `u`]
          gas_events_current_nonterminator) >> simp[frame_events_rest_def]) >>
      `!fuel. gas_prefix c s.vs_gas_readings = gas_prefix c t.vs_gas_readings /\
         gas_event_pad del
           (frame_events_rest fuel C fn (u with vs_inst_idx := SUC s.vs_inst_idx))
           (DROP c s.vs_gas_readings) (DROP c t.vs_gas_readings)` by
        (gen_tac >> qpat_assum `!fuel. gas_event_pad _ _ _ _` (qspec_then `fuel` mp_tac) >>
         qpat_assum `!fuel. frame_events_rest _ _ _ _ = _` (qspec_then `fuel` (fn th => rewrite_tac[th])) >>
         Cases_on `i.inst_opcode = GAS` >> simp[gas_events_step_def,gas_event_pad_def,Abbr `c`] >> metis_tac[]) >>
      `gas_prefix c s.vs_gas_readings = gas_prefix c t.vs_gas_readings` by metis_tac[] >>
      mp_tac (Q.INST [`src` |-> `s.vs_gas_readings`,`pre` |-> `gas_prefix c s.vs_gas_readings`,
        `tail` |-> `DROP c s.vs_gas_readings`] frame_filling_extend) >>
      impl_tac
      >- (conj_tac >- first_assum ACCEPT_TAC >>
          qunabbrev_tac `c` >> POP_ASSUM_LIST (K ALL_TAC) >>
          Cases_on `i.inst_opcode = GAS` >> simp[] >>
          Cases_on `s.vs_gas_readings` >> simp[gas_prefix_def] >>
          qexists_tac `1` >> simp[]) >>
      simp[frame_gas_link_def]) >>
  `i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by (Cases_on `i.inst_opcode` >> fs[is_terminator_def]) >>
  `!fuel. step_inst fuel C i s = OK u` by metis_tac[step_inst_non_invoke] >>
  `u.vs_gas_readings = s.vs_gas_readings` by
    (mp_tac (Q.SPECL [`0`,`C`,`i`,`s`] (cj 1 gas_count_suffix)) >>
     simp[gas_count_suffix_def,Once gas_count_step_def]) >>
  `s1.vs_gas_readings = s.vs_gas_readings` by metis_tac[frame_continuation_entry] >>
  `!fuel. frame_events_rest (SUC fuel) C fn s = frame_events_rest fuel C fn s1` by
    (gen_tac >>
     `exec_block (SUC fuel) C b s = OK u` by simp[Once exec_block_def] >>
     `gas_events_block (SUC fuel) C fn.fn_name b s = []` by
       simp[Once gas_events_block_def,gas_events_step_def] >>
     simp[frame_events_rest_def] >>
     qpat_assum `enters_block fn u s1` (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
     imp_res_tac venomExecProofsTheory.eval_phis_preserves_current_bb >>
     simp[Once gas_events_blocks_def]) >>
  qpat_x_assum `frame_gas_link _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [frame_gas_link_def]) >>
  simp[frame_gas_link_def] >> metis_tac[]
QED

Theorem frame_revert_events[local]:
  !d s.
    get_instruction b (s.vs_inst_idx + d) = SOME i /\ i.inst_opcode = REVERT /\
    (!n j. n < d /\ get_instruction b (s.vs_inst_idx + n) = SOME j ==>
       MEM j.inst_opcode [ASSIGN; RETURNDATACOPY]) ==>
    gas_events_block k C owner b s = []
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (fs[] >> simp[Once gas_events_block_def, gas_events_step_def,is_terminator_def] >>
      Cases_on `step_inst k C i s` >> simp[]) >>
  Cases_on `get_instruction b s.vs_inst_idx` >> simp[Once gas_events_block_def] >>
  rename1 `get_instruction b s.vs_inst_idx = SOME j` >>
  `MEM j.inst_opcode [ASSIGN; RETURNDATACOPY]` by
    (first_x_assum (qspecl_then [`0`,`j`] mp_tac) >> simp[]) >>
  simp[gas_events_step_def] >>
  Cases_on `step_inst k C j s` >> fs[is_terminator_def] >>
  first_x_assum irule >> fs[ADD_CLAUSES] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`SUC n`,`j'`] mp_tac) >> simp[ADD_CLAUSES]
QED

Theorem frame_corridor_read_free:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  (!x y. revert_forward_pair b x y ==> ~(x < s.vs_inst_idx /\ s.vs_inst_idx <= y)) /\
  (decode_stop G tn fn s \/ in_revert_forward fn s) ==>
  gas_count_block k C b s = 0
Proof
  strip_tac >-
    (drule_all decode_stop_at_block >> strip_tac >>
     mp_tac (Q.INST [`tb` |-> `b`,`bb` |-> `b`,`fuel` |-> `k`,`ctx` |-> `C`] decode_abort_prefix_block_replay) >>
     simp[] >> strip_tac >> metis_tac[gas_events_length,LENGTH_NIL]) >>
  `?y. revert_forward_pair b s.vs_inst_idx y` by
    (qpat_x_assum `in_revert_forward fn s`
       (strip_assume_tac o REWRITE_RULE [in_revert_forward_def, revert_forward_at_def]) >>
     gvs[] >- (qexists_tac `j` >> simp[]) >>
     `j < s.vs_inst_idx` by fs[revert_forward_pair_def] >>
     qpat_x_assum `!x y. revert_forward_pair _ _ _ ==> _`
       (qspecl_then [`j`,`s.vs_inst_idx`] mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `revert_forward_pair b s.vs_inst_idx _`
    (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
  gvs[] >>
  `gas_events_block k C fn.fn_name b s = []` by
    (irule frame_revert_events >>
     rename1 `get_instruction b y = SOME ri` >>
     qexistsl_tac [`y - s.vs_inst_idx`,`ri`] >>
     simp[] >> rpt strip_tac >> Cases_on `n` >> gvs[] >>
     rename1 `SUC d < y - s.vs_inst_idx` >>
     `s.vs_inst_idx < SUC d + s.vs_inst_idx /\
      SUC d + s.vs_inst_idx < y` by decide_tac >> metis_tac[]) >>
  metis_tac[gas_events_length,LENGTH_NIL]
QED

Theorem frame_local_replay:
  frame_gas_link del C fn gs p s t /\
  (!e. FST e = fn.fn_name ==> ~del e) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ i.inst_opcode <> INVOKE ==>
  lift_result
    (\u v. v = u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)
    (\u v. v = u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)
    (\u v. v = u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)
    (step_inst 0 C i (s with vs_gas_readings := t.vs_gas_readings)) (step_inst 0 C i s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    ((map_every assume_tac o CONJUNCTS) o REWRITE_RULE [frame_gas_link_def]) >>
  `~del (fn.fn_name,i.inst_id)` by metis_tac[pairTheory.FST] >>
  `isPREFIX (gas_events_step 0 C fn.fn_name i s) (frame_events_rest 0 C fn s)` by
    simp[frame_events_rest_def,Once gas_events_block_def,IS_PREFIX_APPEND,APPEND_ASSOC] >>
  `gas_event_pad del (gas_events_step 0 C fn.fn_name i s) s.vs_gas_readings t.vs_gas_readings` by
    metis_tac[gas_event_pad_prefix] >>
  `gas_prefix (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings =
    gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings` by
    (Cases_on `i.inst_opcode = GAS` >> simp[] >>
     qpat_x_assum `gas_event_pad del (gas_events_step _ _ _ _ _) _ _` mp_tac >>
     simp[gas_events_step_def,gas_event_pad_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`i` |-> `i`,`s` |-> `s with vs_gas_readings := t.vs_gas_readings`,
    `C` |-> `C`,`owner` |-> `fn.fn_name`,`fuel` |-> `0`,`gs` |-> `s.vs_gas_readings`]
    gas_step_prefix_result) >>
  Cases_on `i.inst_opcode = GAS` >> simp[gas_events_step_def] >> metis_tac[]
QED

Theorem o2_frame_run:
  (!a b. Stack a b <=>
     LIST_REL (\f g. g = f with cf_state :=
       (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) a b) /\
  (!p i G tn s. Reach p i G tn s <=>
     !zs. ?ss. Stack stk ss /\
       frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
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
                 frame_reachable F (root with vs_gas_readings := p ++ s.vs_gas_readings)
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
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `RunFrom = (\C g b s k. block_run k C g b s)` by simp[FUN_EQ_THM,block_run_def] >>
  pop_assum SUBST_ALL_TAC >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `!C g b s k. block_run k C g b s = _` kall_tac >>
  qabbrev_tac `Obs = (\D orig r r'. case (r,r') of
    (IntRet ir u,IntRet jr v) =>
      (?ri ss G1 tn1. ri.inst_opcode = RET /\ Stack stk ss /\ active_inst fn ri u /\
        frame_reachable F (root with vs_gas_readings := orig) X ss PG G1 tn1 fn ri u /\
        ld_memory_agree (fmp_ld_sites sm0) (fmp_memory_ceiling eom fl0)
          tn1.t_mem u.vs_memory v.vs_memory /\
        ld_shared_agree D u.vs_call_ctx.cc_address tn1 (u with vs_gas_readings := v.vs_gas_readings) v) /\
      ir.iret_values = jr.iret_values /\ ir.iret_adopt_fmp = NONE /\
      jr.iret_adopt_fmp = NONE /\ u.vs_returndata = v.vs_returndata
    | _ => StopRel D r r')` >>
  `!D orig r r'. StopRel D r r' ==> Obs D orig r r' /\ terminates r /\ terminates r' /\
      (!v. r <> OK v /\ r' <> OK v) /\
      !zs. Obs D orig (exec_result_map (\u. u with vs_gas_readings := zs) r) r'` by
    (rpt gen_tac >> Cases_on `r` >> Cases_on `r'` >>
     simp[Abbr `Obs`,terminates_def,dead_result_rel_def,exec_result_map_def]) >>
  `!D p sm lo fl G tn i b b' s t zs. Point D p sm lo fl G tn i b b' s t ==>
      Point D p sm lo fl G tn i b b' (s with vs_gas_readings := zs) t` by
    (simp[active_inst_def] >> metis_tac[]) >>
  `!p i G tn s orig. Reach p i G tn s /\
      (orig = p ++ s.vs_gas_readings \/ s.vs_gas_readings = [] /\
       isPREFIX orig p /\ EVERY ($=0w) (DROP (LENGTH orig) p)) ==>
      ?ss. Stack stk ss /\ frame_reachable F (root with vs_gas_readings := orig) X ss PG G tn fn i s` by
    (rpt gen_tac >> strip_tac >>
     `!zs. ?ss. Stack stk ss /\ frame_reachable F (root with vs_gas_readings := p ++ zs)
        X ss PG G tn fn i (s with vs_gas_readings := zs)` by
       metis_tac[frame_reachable_while_unrestricted] >>
     mp_tac (Q.INST [`C` |-> `X`,`gf` |-> `orig`,`zs0` |-> `s.vs_gas_readings`] frame_reachable_at_filling) >>
     qpat_assum `!a b. Stack a b <=> _` (fn th =>
       qpat_x_assum `!zs. ?ss. Stack stk ss /\ frame_reachable F _ _ _ _ _ _ _ _ _`
         (assume_tac o REWRITE_RULE [th])) >>
     simp[]) >>
  `!j C g b s. terminates (block_run j C g b s) ==> terminates (exec_block j C b s)` by
    (rpt gen_tac >> Cases_on `exec_block j C b s` >> simp[block_run_def,terminates_def]) >>
  `!b s n t c. Prefix b s n t c /\ lookup_block s.vs_current_bb fn'.fn_blocks = SOME b ==>
    t.vs_gas_readings = DROP c s.vs_gas_readings /\
    (!k. block_run k X' fn' b s = block_run k X' fn' b t)` by
    (qpat_assum `!b t n u c. Prefix b t n u c <=> _` (simp o single) >>
     rpt gen_tac >> strip_tac >> conj_tac
     >- (irule frame_prefix_readings >> conj_tac >- fs[EVERY_MEM] >>
         qexistsl_tac [`X'`,`fn'`,`0`] >> simp[]) >>
     gen_tac >> irule frame_continue_target_prefix >> simp[] >> qexists_tac `n` >> simp[]) >>
  qabbrev_tac `del = \e. FST e <> fn.fn_name /\ Del e` >>
  `!k d D orig p sm lo fl G tn i b b' s t.
      Point D p sm lo fl G tn i b b' s t /\
      frame_gas_link del X fn gs p s t /\ frame_gas_link del X fn orig p s t /\
      d = LENGTH b.bb_instructions - s.vs_inst_idx ==>
      runs_rel_at k (Obs D orig) (\j. block_run j X fn b s) (\j. block_run j X' fn' b' t)` by
    (completeInduct_on `k` >> completeInduct_on `d` >> rpt gen_tac >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t <=> _`
       (fn th => qpat_assum `Point D p sm lo fl G tn i b b' s t`
          (strip_assume_tac o MATCH_MP (iffLR (SPEC_ALL th)))) >>
     qabbrev_tac `sa = Align s t` >>
     qpat_assum `frame_gas_link del X fn gs p s t`
       ((map_every assume_tac o CONJUNCTS) o REWRITE_RULE [frame_gas_link_def]) >>
     Cases_on `decode_stop G tn fn s \/ in_revert_forward fn s`
     >- (`!j. exec_block j X b sa = exec_result_map (\u. u with vs_gas_readings := t.vs_gas_readings)
                 (exec_block j X b s)` by
           (gen_tac >> mp_tac (Q.SPECL [`j`,`X`,`b`,`s`,`t.vs_gas_readings`] (cj 2 frame_read_free_replay)) >>
            impl_tac >- (irule frame_corridor_read_free >> metis_tac[]) >> simp[Abbr `sa`]) >>
         mp_tac (Q.INST [`C` |-> `X`] frame_abort_corridor) >>
         impl_tac >- asm_rewrite_tac[] >> strip_tac
         >- (rename1 `!j. exec_block j X b s = Abort a u` >>
             `!j. block_run j X fn b s = Abort a u` by simp[block_run_def] >>
             qpat_assum `!D p sm lo fl G tn i b b' s t r. _ ==> ?r'. _`
               (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,
                 `Abort a (u with vs_gas_readings := t.vs_gas_readings)`] mp_tac) >>
             impl_tac >- simp[exec_result_map_def,Abbr `sa` ] >>
             disch_then strip_assume_tac >> irule runs_rel_at_stopped_block >>
             qexistsl_tac [`Abort a u`,`r'`] >> simp[terminates_def] >>
             qpat_assum `!D r r'. StopRel D r r' <=> _` (fn th =>
               qpat_x_assum `StopRel D _ r'` (mp_tac o REWRITE_RULE [th]) >>
               Cases_on `r'` >> simp[Abbr `Obs`,terminates_def,th])) >>
         `!j. ~terminates (exec_block j X' b' t)` by
           (gen_tac >> strip_tac >>
            qpat_assum `!D p sm lo fl G tn i b b' s t k. _ ==> _`
              (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,`j`] mp_tac) >>
            impl_tac >- simp[] >>
            qpat_assum `Abbrev (sa = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
            PURE_ASM_REWRITE_TAC [COND_CLAUSES] >> disch_then strip_assume_tac >>
            qpat_assum `!k. ~terminates (exec_block k X b s)` (qspec_then `0` mp_tac) >>
            qpat_assum `!j. exec_result_map _ (exec_block j X b s) = Abort _ _` (qspec_then `0` mp_tac) >>
            Cases_on `exec_block 0 X b s` >> simp[terminates_def,exec_result_map_def]) >>
         simp[runs_rel_at_def] >> metis_tac[]) >>
     qpat_x_assum `~(decode_stop G tn fn s \/ in_revert_forward fn s)`
       (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
     Cases_on `i.inst_opcode = INVOKE`
     >- (qpat_assum `!p sm lo fl G tn i b b' s t. _ ==> ?n t0 i'. _`
           (qspecl_then [`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`] mp_tac) >>
         impl_tac >- (simp[Abbr `del`] >> metis_tac[]) >>
         disch_then (qx_choosel_then [`n`,`t0`,`i'`] strip_assume_tac) >>
         `!j. block_run j X' fn' b' t = block_run j X' fn' b' t0` by metis_tac[] >>
         qpat_assum `!D. Point _ _ _ _ _ _ _ _ _ _ _ _ ==> runs_rel _ _ _` (qspec_then `D` mp_tac) >>
         impl_tac >- simp[] >> disch_then assume_tac >>
         qpat_assum `runs_rel _ _ _` (fn th => let val post = hd (#2 (strip_comb (concl th)))
                     in qabbrev_tac `CallPost = ^post` end) >>
         qabbrev_tac `Link = \r r'. CallPost r r' /\ ?j. step_inst j X i s = r` >>
         `runs_rel_at k Link (\j. step_inst j X i s) (\j. step_inst j X' i' t0)` by
           (qpat_assum `runs_rel CallPost _ _` (qspec_then `k` mp_tac o REWRITE_RULE [runs_rel_all_fuels]) >>
            simp[runs_rel_at_def,Abbr `Link`] >> metis_tac[]) >>
         `!j. block_run j X fn b s = (case step_inst j X i s of OK u =>
                  block_run j X fn b (u with vs_inst_idx := SUC s.vs_inst_idx) | r => r)` by
           metis_tac[block_run_invoke] >>
         `!j. block_run j X' fn' b' t0 = (case step_inst j X' i' t0 of OK v =>
                  block_run j X' fn' b' (v with vs_inst_idx := SUC t0.vs_inst_idx) | r => r)` by
           metis_tac[block_run_invoke] >>
         asm_rewrite_tac[] >>
         irule (BETA_RULE (Q.INST [
           `First` |-> `\j. step_inst j X i s`, `First'` |-> `\j. step_inst j X' i' t0`,
           `Next` |-> `\u j. block_run j X fn b (u with vs_inst_idx := SUC s.vs_inst_idx)`,
           `Next'` |-> `\v j. block_run j X' fn' b' (v with vs_inst_idx := SUC t0.vs_inst_idx)`]
           runs_rel_at_continue_ok)) >>
         conj_tac
         >- (rpt strip_tac >> irule (cj 1 venomExecProofsTheory.fuel_mono) >>
             conj_tac >- (Cases_on `step_inst k' X i s` >> fs[terminates_def]) >>
             qexists_tac `k'` >> simp[]) >>
         conj_tac
         >- (rpt strip_tac >> irule block_run_fuel_mono >>
             conj_tac >- (Cases_on `block_run k' X fn b (u with vs_inst_idx := SUC s.vs_inst_idx)` >> fs[terminates_def]) >> simp[]) >>
         qexists_tac `Link` >> simp[] >>
            (rpt gen_tac >> Cases_on `r` >> Cases_on `r'` >>
                qpat_assum `!D r r'. StopRel D r r' <=> _` (fn th =>
                  simp_tac (srw_ss()) [Abbr `Link`,Abbr `CallPost`,Abbr `Obs`,th]) >> rpt strip_tac >>
                rename1 `step_inst fuel0 X i s = OK u` >>
                rename1 `Point D (p ++ pre) sm1 lo1 fl _ _ j b b' _ (v with vs_inst_idx := SUC t0.vs_inst_idx)` >>
                `s.vs_gas_readings = pre ++ u.vs_gas_readings \/
                  u.vs_gas_readings = [] /\ ?m. pre = s.vs_gas_readings ++ REPLICATE m 0w` by
                  (Cases_on `u.vs_gas_readings = []` >- metis_tac[] >> disj1_tac >>
                   `u.vs_gas_readings = DROP (gas_count_step fuel0 X i s) s.vs_gas_readings` by
                     (mp_tac (Q.SPECL [`fuel0`,`X`,`i`,`s`] (cj 1 gas_count_suffix)) >> simp[gas_count_suffix_def]) >>
                   `gas_count_step fuel0 X i s < LENGTH s.vs_gas_readings` by
                     (qpat_assum `u.vs_gas_readings = DROP (gas_count_step _ _ _ _) _` (fn th =>
                        qpat_assum `u.vs_gas_readings <> []` (mp_tac o REWRITE_RULE [th,DROP_EQ_NIL])) >> decide_tac) >>
                   `pre = gas_prefix (gas_count_step fuel0 X i s) s.vs_gas_readings` by metis_tac[] >>
                   qpat_assum `u.vs_gas_readings = DROP (gas_count_step _ _ _ _) _` (PURE_REWRITE_TAC o single) >>
                   simp[gas_prefix_def,TAKE_APPEND1,TAKE_DROP]) >>
                qabbrev_tac `w = u with vs_inst_idx := SUC s.vs_inst_idx` >>
                qabbrev_tac `z = v with vs_inst_idx := SUC t0.vs_inst_idx` >>
                `!gf. frame_gas_link del X fn gf p s t ==> frame_gas_link del X fn gf (p ++ pre) w z` by
                  (gen_tac >> simp_tac (srw_ss()) [frame_gas_link_def,Abbr `w`,Abbr `z`] >>
                   disch_then (map_every assume_tac o CONJUNCTS) >>
                   conj_tac >- (irule frame_filling_extend >> qexists_tac `s.vs_gas_readings` >>
                     conj_tac >- first_assum ACCEPT_TAC >>
                     FIRST [disj1_tac >> first_assum ACCEPT_TAC,
                       disj2_tac >> conj_tac >- first_assum ACCEPT_TAC >>
                       rename1 `pre = s.vs_gas_readings ++ REPLICATE m 0w` >> qexists_tac `m` >> first_assum ACCEPT_TAC]) >>
                   first_assum ACCEPT_TAC) >>
                `LENGTH b.bb_instructions - w.vs_inst_idx < d` by
                  (simp[Abbr `w`] >>
                   qpat_assum `get_instruction b s.vs_inst_idx = SOME i` (mp_tac o MATCH_MP frame_index_step_decreases) >> simp[]) >>
                qpat_assum `!m. m < d ==> _`
                  (fn ih => qpat_assum `LENGTH b.bb_instructions - w.vs_inst_idx < d`
                    (fn dec => mp_tac (Q.SPECL [`D`,`orig`,`p ++ pre`,`sm1`,`lo1`,`fl`,
                       `DRESTRICT G (COMPL (set i.inst_outputs))`,`tn1`,`j`,`b`,`b'`,`w`,`z`]
                       (MP (Q.SPEC `LENGTH b.bb_instructions - w.vs_inst_idx` ih) dec)))) >>
                impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[Abbr `w`,Abbr `z`]) >>
                simp[Abbr `w`,Abbr `z`])) >>
     `lift_result
       (\u v. v = u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)
       (\u v. v = u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)
       (\u v. v = u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)
       (step_inst 0 X i sa) (step_inst 0 X i s)` by
       (simp[Abbr `sa`] >> irule frame_local_replay >> conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl_tac [`b`,`del`,`fn`,`gs`,`p`] >> simp[Abbr `del`]) >>
     Cases_on `step_inst 0 X i sa` >> Cases_on `step_inst 0 X i s` >>
     qpat_x_assum `lift_result _ _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [lift_result_def]) >>
     qpat_assum `i.inst_opcode <> INVOKE` (fn ni =>
       qpat_assum `step_inst 0 X i s = _` (fn th =>
         let val res = rhs (concl th) val eq = MATCH_MP step_inst_non_invoke ni in
           sg `!fuel. step_inst fuel X i s = ^res` >-
             (gen_tac >> PURE_REWRITE_TAC [eq] >> ACCEPT_TAC (REWRITE_RULE [eq] th))
         end))
     >- (rename1 `step_inst 0 X i sa = OK u` >>
         qabbrev_tac `ur = u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings` >>
         `!fuel. step_inst fuel X i s = OK ur` by
           (gen_tac >> qpat_assum `i.inst_opcode <> INVOKE` (fn th =>
              qpat_x_assum `step_inst 0 X i s = OK _` (mp_tac o REWRITE_RULE [MATCH_MP step_inst_non_invoke th]) >>
              REWRITE_TAC [MATCH_MP step_inst_non_invoke th]) >> simp[Abbr `ur`]) >>
         Cases_on `is_terminator i.inst_opcode`
         >- (non_invoke_jump_facts () >>
             `i.inst_opcode <> GAS` by (strip_tac >> fs[is_terminator_def]) >>
             `u.vs_gas_readings = t.vs_gas_readings` by
               (mp_tac (Q.SPECL [`0`,`X`,`i`,`sa`] (cj 1 gas_count_suffix)) >>
                simp_tac (srw_ss()) [gas_count_suffix_def,Once gas_count_step_def] >>
                qpat_assum `step_inst 0 X i sa = OK u` (fn th => REWRITE_TAC [th]) >>
                simp[Abbr `sa`]) >>
             qpat_assum `!D p sm lo fl G tn i b b' s t u. Point D p sm lo fl G tn i b b' s t /\ _ ==> ?v. _`
               (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,`u`] mp_tac) >>
             impl_tac >- (qpat_assum `Abbrev (sa = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >> simp[]) >>
             disch_then strip_assume_tac >>
             rename1 `!j. exec_block j X' b' t = OK v` >>
             `!j. block_run j X fn b s = run_blocks j X fn ur` by
               (gen_tac >> mp_tac (Q.SPECL [`j`,`X`,`fn`,`b`,`s`,`i`,`ur`] block_run_terminator) >>
                impl_tac >- (simp[] >> simp[Abbr `ur`]) >> simp[]) >>
             `!j. block_run j X' fn' b' t = run_blocks j X' fn' v` by simp[block_run_def] >>
             Cases_on `?s1. enters_block fn u s1`
             >- (pop_assum strip_assume_tac >>
                 qpat_assum `!s1. enters_block fn u s1 ==> _` (drule_then strip_assume_tac) >>
                 rename1 `enters_block fn' v tp` >> rename1 `Prefix bt tp n tv 0` >>
                 rename1 `Point D p sm1 lo1 fl1 _ _ j bs bt s1 tv` >>
                 qabbrev_tac `sr = s1 with vs_gas_readings := s.vs_gas_readings` >>
                 `enters_block fn ur sr` by metis_tac[enters_block_restore,Abbr `ur`,Abbr `sr`,DROP_0] >>
                 `lookup_block sr.vs_current_bb fn.fn_blocks = SOME bs` by
                   (qpat_assum `!D p sm lo fl G tn i b b' s t. Point D p sm lo fl G tn i b b' s t <=> _`
                     (fn th => qpat_assum `Point D p sm1 lo1 fl1 _ _ j bs bt s1 tv` (mp_tac o REWRITE_RULE [th])) >>
                    simp[Abbr `sr`]) >>
                 `!r. run_blocks (SUC r) X fn ur = block_run r X fn bs sr` by metis_tac[frame_continuation_entry_at] >>
                 `!r. run_blocks (SUC r) X' fn' v = block_run r X' fn' bt tv` by
                   metis_tac[frame_continuation_entry_at] >>
                 `tv.vs_gas_readings = t.vs_gas_readings` by metis_tac[frame_continuation_entry,DROP_0] >>
                 `!gf. frame_gas_link del X fn gf p s t ==> frame_gas_link del X fn gf p sr tv` by
                   (rpt strip_tac >> irule (cj 2 frame_gas_link_step) >>
                    qexistsl_tac [`b`,`i`,`s`,`t`,`ur`] >> simp[Abbr `ur`]) >>
                 Cases_on `k` >- simp[runs_rel_at_def,frameGasEventsTheory.run_blocks_zero_error,terminates_def] >>
                 irule runs_rel_at_suc >> qexistsl_tac [`\r. block_run r X fn bs sr`,`\r. block_run r X' fn' bt tv`] >>
                 conj_tac >- simp[] >>
                 rename1 `runs_rel_at k0 _ _ _` >>
                 qpat_assum `!m. m < SUC k0 ==> _` (fn ih =>
                   mp_tac (Q.SPECL [`LENGTH bs.bb_instructions - sr.vs_inst_idx`,`D`,`orig`,`p`,`sm1`,`lo1`,`fl1`,`entry_prov fn u G`,
                    `entry_taint_vars fn u tn`,`j`,`bs`,`bt`,`sr`,`tv`]
                     (MP (Q.SPEC `k0` ih) (DECIDE ``k0 < SUC k0``)))) >>
                 impl_tac >- (conj_tac
                   >- (simp_tac (srw_ss()) [Abbr `sr`] >> metis_tac[]) >>
                   simp_tac (srw_ss()) [] >> conj_tac >> first_x_assum irule >> first_assum ACCEPT_TAC) >>
                 simp[]) >>
             `~(?s1. enters_block fn ur s1)` by
               (strip_tac >>
                `ur with vs_gas_readings := t.vs_gas_readings = u` by simp[Abbr `ur`,venom_state_component_equality] >>
                qpat_assum `enters_block fn ur _` (mp_tac o Q.INST [`gs` |-> `t.vs_gas_readings`] o MATCH_MP enters_block_restore) >>
                qpat_assum `~(?s1. enters_block fn u s1)` mp_tac >>
                simp[]) >>
             simp[runs_rel_at_def] >> metis_tac[frame_continuation_enters]) >>
         ordinary_post `D` >> disch_then strip_assume_tac >>
         qabbrev_tac `w = ur with vs_inst_idx := SUC s.vs_inst_idx` >>
         qabbrev_tac `c = if i.inst_opcode = GAS then 1 else 0` >>
         `!j. block_run j X fn b s = block_run j X fn b w` by
           (gen_tac >> mp_tac (Q.SPECL [`j'`,`X`,`fn`,`b`,`s`,`i`,`ur`] block_run_step) >>
            simp[Abbr `w`]) >>
         `v.vs_gas_readings = DROP c t.vs_gas_readings /\ !j. block_run j X' fn' b' t = block_run j X' fn' b' v` by
           metis_tac[Abbr `c`] >>
         `!gf. frame_gas_link del X fn gf p s t ==>
           frame_gas_link del X fn gf (p ++ gas_prefix c t.vs_gas_readings) w v` by
           (rpt strip_tac >> mp_tac (Q.SPECL [`del`,`X`,`fn`,`gf`,`p`,`s`,`t`,`b`,`i`,`ur`,`v`] (cj 1 frame_gas_link_step)) >>
            impl_tac >- simp[Abbr `del`,Abbr `c`] >> simp[Abbr `w`,Abbr `c`]) >>
         `Point D (p ++ gas_prefix c t.vs_gas_readings) sm1 lo1 fl (step_prov PG G i u)
            (step_taint i (Align s t) u tn) j b b' w v` by
           (qpat_assum `!D p sm lo fl G tn i b b' s t zs. Point D p sm lo fl G tn i b b' s t ==> _`
             (fn th => qpat_assum `Point D (p ++ _) sm1 lo1 fl _ _ j b b' _ v`
               (mp_tac o Q.INST [`zs` |-> `DROP c s.vs_gas_readings`] o MATCH_MP (SPEC_ALL th))) >>
            simp_tac (srw_ss()) [Abbr `w`,Abbr `ur`,Abbr `c`]) >>
         asm_rewrite_tac[] >> qpat_assum `!m. m < d ==> _` (qspec_then `LENGTH b.bb_instructions - w.vs_inst_idx` mp_tac) >>
         impl_tac >- (simp[Abbr `w`] >>
                   qpat_assum `get_instruction b s.vs_inst_idx = SOME i` (mp_tac o MATCH_MP frame_index_step_decreases) >> simp[]) >>
         disch_then (qspecl_then [`D`,`orig`,`p ++ gas_prefix c t.vs_gas_readings`,`sm1`,`lo1`,`fl`,
             `step_prov PG G i u`,`step_taint i (Align s t) u tn`,`j`,`b`,`b'`,`w`,`v`] mp_tac) >>
         impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >> simp[])
     >- (rename1 `step_inst 0 X i sa = Halt u` >>
         qpat_assum `!D p sm lo fl G tn i b b' s t r. _ ==> ?r'. _`
           (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,`Halt u`] mp_tac) >>
         impl_tac >- simp[Abbr `sa`] >> strip_tac >>
         irule runs_rel_at_stopped_block >>
         qexistsl_tac [`Halt (u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)`,`r'`] >>
         simp[block_run_def,Once exec_block_def,terminates_def] >>
         qpat_assum `!D r r'. StopRel D r r' <=> _` (fn th =>
           qpat_x_assum `StopRel D _ r'` (mp_tac o REWRITE_RULE [th]) >>
           Cases_on `r'` >> simp[Abbr `Obs`,terminates_def,dead_result_rel_def,th]))
     >- (rename1 `step_inst 0 X i sa = Abort a u` >>
         qpat_assum `!D p sm lo fl G tn i b b' s t r. _ ==> ?r'. _`
           (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,`Abort a u`] mp_tac) >>
         impl_tac >- simp[Abbr `sa`] >> strip_tac >>
         irule runs_rel_at_stopped_block >>
         qexistsl_tac [`Abort a (u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)`,`r'`] >>
         simp[block_run_def,Once exec_block_def,terminates_def] >>
         qpat_assum `!D r r'. StopRel D r r' <=> _` (fn th =>
           qpat_x_assum `StopRel D _ r'` (mp_tac o REWRITE_RULE [th]) >>
           Cases_on `r'` >> simp[Abbr `Obs`,terminates_def,dead_result_rel_def,th]))
     >- (rename1 `step_inst 0 X i sa = IntRet ir u` >>
         qpat_assum `!D p sm lo fl G tn i b b' s t ir u. _ ==> ?jr v. _`
           (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,`ir`,`u`] mp_tac) >>
         impl_tac >- simp[Abbr `sa`] >> strip_tac >>
         `?ss. Stack stk ss /\ frame_reachable F (root with vs_gas_readings := orig) X ss PG G tn fn i s` by
           (qpat_assum `frame_gas_link del X fn orig p s t` (strip_assume_tac o REWRITE_RULE [frame_gas_link_def]) >> metis_tac[]) >>
         `u = s with vs_gas_readings := t.vs_gas_readings` by
           (qpat_assum `!s t. Align s t = _` (fn th => qpat_assum `u = Align s t` (ACCEPT_TAC o REWRITE_RULE [th]))) >>
         `v.vs_gas_readings = t.vs_gas_readings` by
           (qpat_assum `u = s with vs_gas_readings := t.vs_gas_readings` (fn th =>
             qpat_assum `ld_shared_agree _ _ _ u v` (mp_tac o REWRITE_RULE [th,ld_shared_agree_def])) >> simp[]) >>
         `!fuel. step_inst fuel X i s = IntRet ir s` by
           (gen_tac >> qpat_assum `!fuel. step_inst fuel X i s = IntRet _ _` (qspec_then `fuel` mp_tac) >>
            simp[venom_state_component_equality]) >>
         irule runs_rel_at_fixed >> qexistsl_tac [`IntRet ir s`,`IntRet jr v`] >>
         simp[block_run_def,Once exec_block_def,terminates_def,Abbr `Obs`] >>
         qpat_x_assum `u = s with vs_gas_readings := t.vs_gas_readings` SUBST_ALL_TAC >>
         qpat_x_assum `ir = _` SUBST_ALL_TAC >>
         conj_tac >- (qexistsl_tac [`i`,`ss`,`G`,`tn`] >>
           qpat_assum `!a b. Stack a b <=> _` (fn th => qpat_assum `Stack stk ss` (assume_tac o REWRITE_RULE [th])) >>
           qpat_assum `ld_memory_agree _ _ _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
           qpat_assum `ld_shared_agree _ _ _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
           simp[Abbr `sa`]) >> fs[]) >>
     rename1 `step_inst 0 X i sa = Error e` >>
     `!j. ~terminates (exec_block j X' b' t)` by
       (gen_tac >> strip_tac >>
        qpat_assum `!D p sm lo fl G tn i b b' s t k. _ ==> _`
          (qspecl_then [`D`,`p`,`sm`,`lo`,`fl`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`,`j`] mp_tac) >>
        impl_tac >- simp[] >> simp[Abbr `sa`,terminates_def]) >>
     `!j. ~terminates (block_run j X' fn' b' t)` by metis_tac[] >>
     `!j. exec_block j X b s = Error s''` by (gen_tac >> simp[Once exec_block_def]) >>
     `!j. ~terminates (block_run j X fn b s)` by simp[block_run_def,terminates_def] >>
     simp[runs_rel_at_def]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `frame_gas_link del X fn gs p s t` by simp[Abbr `del`] >>
  `frame_gas_link del X fn (p ++ s.vs_gas_readings) p s t` by
    (qpat_assum `frame_gas_link del X fn gs p s t` (mp_tac o REWRITE_RULE [frame_gas_link_def]) >>
     simp_tac (srw_ss()) [frame_gas_link_def]) >>
  simp_tac (srw_ss()) [runs_rel_all_fuels] >>
  gen_tac >> qpat_assum `!k d D orig p sm lo fl G tn i b b' s t. _ ==> _`
    (qspecl_then [`k`,`LENGTH b.bb_instructions - s.vs_inst_idx`,`D`,`p ++ s.vs_gas_readings`,
      `p`,`sm`,`lo`,`fl0`,`G`,`tn`,`i`,`b`,`b'`,`s`,`t`] mp_tac) >>
  simp[Abbr `Obs`]
QED
