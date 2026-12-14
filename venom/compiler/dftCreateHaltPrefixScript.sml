Theory dftCreateHaltPrefix
Ancestors
  dftCreateHaltSchedule dftGasInvInversion dftGasInvTraceOrder dftGasInvFuel
  dftGasInvFlexibleTrace dftGasOracleDefs dftGasSimLocalBoundary dftRunRel
  dftSsaPreserve dftScheduleOrder instIdxIndep venomExecSemantics venomInst venomState
  dftGasInvCreateCrossing dftGasInvCrossingProbe dftGasRequestObservation venomInstProofs1 lowerDloadPtrCreateInterfaces
  list rich_list sorting arithmetic
Libs
  stepInstBaseLib

Theorem create_halt_ftrace_unique:
  !xs s t t'. inv_ev_ftrace orc p d C xs s t /\
               inv_ev_ftrace orc p d C xs s t' ==> t = t'
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  `ev_step orc p d (fuel + fuel') C h s = OK u` by
    (match_mp_tac ev_step_fuel_extend >> simp[]) >>
  `ev_step orc p d (fuel' + fuel) C h s = OK u'` by
    (match_mp_tac ev_step_fuel_extend >> simp[]) >>
  `u = u'` by fs[ADD_COMM] >> metis_tac[]
QED

Theorem create_halt_prefix_union:
  ALL_DISTINCT (sp ++ i::ss) /\ PERM (tp ++ i::ts) (sp ++ i::ss) /\
  EVERY included sp /\
  (!x z. id_before (sp ++ i::ss) x z /\ id_before (tp ++ i::ts) z x ==>
         dft_gas_swap_pair x z /\ inst_wf x /\ inst_wf z) /\
  inv_ev_ftrace orc p d C (FILTER included (sp ++ i::ss)) s0 u ==>
  ?sr tr mid.
    inv_ev_ftrace orc p d C sp s0 sr /\
    inv_ev_ftrace orc p d C (FILTER included tp) s0 tr /\
    inv_ev_ftrace orc p d C (FILTER (\x. included x /\ MEM x tp) ss) sr mid /\
    inv_ev_ftrace orc p d C (FILTER (\x. ~MEM x tp) sp) tr mid
Proof
  strip_tac >>
  `ALL_DISTINCT (tp ++ i::ts)` by metis_tac[ALL_DISTINCT_PERM] >>
  `!x. MEM x (tp ++ i::ts) <=> MEM x (sp ++ i::ss)` by metis_tac[PERM_MEM_EQ] >>
  `~MEM i tp /\ ~MEM i sp /\ ~MEM i ss` by (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  qabbrev_tac `extra = FILTER (\x. included x /\ MEM x tp) ss` >>
  qabbrev_tac `remaining = FILTER (\x. included x /\ ~MEM x tp) (i::ss)` >>
  `(!x. MEM x extra <=> included x /\ MEM x tp /\ MEM x ss) /\
   (!x. MEM x remaining <=> included x /\ ~MEM x tp /\ (x = i \/ MEM x ss))` by
    (simp[Abbr `extra`, Abbr `remaining`, MEM_FILTER] >> metis_tac[]) >>
  `ALL_DISTINCT ss /\ ALL_DISTINCT (i::ss)` by fs[ALL_DISTINCT_APPEND] >>
  `ALL_DISTINCT extra /\ ALL_DISTINCT remaining /\
   ALL_DISTINCT (FILTER included (i::ss))` by
    (rpt conj_tac >>
     RULE_ASSUM_TAC (REWRITE_RULE[markerTheory.Abbrev_def]) >>
     ONCE_ASM_REWRITE_TAC[] >> irule FILTER_ALL_DISTINCT >> first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (extra ++ remaining)` by
    (simp[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `PERM (extra ++ remaining) (FILTER included (i::ss))` by
    (irule PERM_ALL_DISTINCT >> simp[MEM_FILTER, MEM_APPEND] >> metis_tac[]) >>
  `FILTER included sp = sp` by fs[FILTER_EQ_ID, EVERY_MEM] >>
  `?sr. inv_ev_ftrace orc p d C sp s0 sr /\
        inv_ev_ftrace orc p d C (FILTER included (i::ss)) sr u` by
    (qpat_x_assum `inv_ev_ftrace orc p d C _ s0 u` mp_tac >>
     simp[FILTER_APPEND_DISTRIB, FILTER_EQ_ID, inv_ev_ftrace_append]) >>
  `inv_ev_ftrace orc p d C (extra ++ remaining) sr u` by
    (irule inv_ftrace_source_sort >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `FILTER included (i::ss)` >>
     `PERM (FILTER included (i::ss)) (extra ++ remaining)` by metis_tac[PERM_SYM] >>
     simp[Excl "FILTER"] >>
     rpt strip_tac >>
     `id_before (sp ++ i::ss) z x` by
       (irule id_before_append_right >> metis_tac[inv_id_before_filter_reflect]) >>
     `id_before (tp ++ i::ts) x z` suffices_by
       metis_tac[dft_gas_swap_pair_sym] >>
     `MEM x tp /\ ~MEM z tp` by
       (qpat_x_assum `id_before (extra ++ remaining) x z` mp_tac >>
        simp[dftSsaPreserveTheory.id_before_append] >> strip_tac
        >- (`id_before ss x z` by
              metis_tac[inv_id_before_filter_reflect, markerTheory.Abbrev_def] >>
            metis_tac[dftSsaPreserveTheory.id_before_append,
                      dftSsaPreserveTheory.id_before_cons, id_before_asym])
        >- (`id_before (i::ss) x z` by
              metis_tac[inv_id_before_filter_reflect, markerTheory.Abbrev_def] >>
            metis_tac[dftSsaPreserveTheory.id_before_append, id_before_asym]) >>
        metis_tac[]) >>
     `MEM z (sp ++ i::ss)` by metis_tac[id_before_mem] >>
     `MEM z (tp ++ i::ts)` by metis_tac[] >>
     irule id_before_append_member >> metis_tac[MEM_APPEND]) >>
  `?mid. inv_ev_ftrace orc p d C extra sr mid` by
    (fs[inv_ev_ftrace_append] >> metis_tac[]) >>
  qabbrev_tac `target_pre = FILTER included tp` >>
  qabbrev_tac `source_only = FILTER (\x. ~MEM x tp) sp` >>
  `ALL_DISTINCT sp /\ ALL_DISTINCT tp` by fs[ALL_DISTINCT_APPEND] >>
  `ALL_DISTINCT (target_pre ++ source_only)` by
    simp[ALL_DISTINCT_APPEND, Abbr `target_pre`, Abbr `source_only`,
         FILTER_ALL_DISTINCT, MEM_FILTER] >>
  `ALL_DISTINCT (sp ++ extra)` by
    (simp[ALL_DISTINCT_APPEND] >> fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `PERM (sp ++ extra) (target_pre ++ source_only)` by
    (irule PERM_ALL_DISTINCT >> simp[] >>
     simp[MEM_APPEND, MEM_FILTER, Abbr `target_pre`, Abbr `source_only`] >>
     fs[EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  `inv_ev_ftrace orc p d C (sp ++ extra) s0 mid` by metis_tac[inv_ev_ftrace_append] >>
  `inv_ev_ftrace orc p d C (target_pre ++ source_only) s0 mid` by
    (irule inv_ftrace_source_sort >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `sp ++ extra` >> simp[] >>
     rpt strip_tac >>
     `id_before (sp ++ i::ss) z x` by
       (qpat_x_assum `id_before (sp ++ extra) z x` mp_tac >>
        simp[dftSsaPreserveTheory.id_before_append, Abbr `extra`,
             dftSsaPreserveTheory.id_before_cons, MEM_FILTER] >>
        metis_tac[inv_id_before_filter_reflect]) >>
     `id_before (tp ++ i::ts) x z` suffices_by metis_tac[dft_gas_swap_pair_sym] >>
     `id_before tp x z \/ id_before sp x z \/ (MEM x tp /\ ~MEM z tp)` by
       (qpat_x_assum `id_before (target_pre ++ source_only) x z` mp_tac >>
        simp[Once dftSsaPreserveTheory.id_before_append, Abbr `target_pre`,
             Abbr `source_only`, MEM_FILTER] >>
        metis_tac[inv_id_before_filter_reflect]) >>
     `~id_before sp x z` by
       metis_tac[dftSsaPreserveTheory.id_before_append, id_before_asym] >>
     `MEM z (tp ++ i::ts)` by metis_tac[id_before_mem] >>
     metis_tac[MEM_APPEND, id_before_append_member, dftSsaPreserveTheory.id_before_append]) >>
  fs[inv_ev_ftrace_append, Abbr `target_pre`, Abbr `source_only`, Abbr `extra`] >>
  metis_tac[]
QED

Theorem create_halt_reference_splice:
  !ws s t n.
    EVERY (\i. ~is_terminator i.inst_opcode) ws /\
    inv_ev_ftrace orc p d C (FILTER selected ws) s t ==>
    inv_ev_ftrace orc p d C
      (FILTER (\i. (selected i \/ i.inst_opcode = NOP) /\
                   ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) ws)
      (s with vs_inst_idx := n)
      (t with vs_inst_idx := n +
        LENGTH (FILTER (\i. (selected i \/ i.inst_opcode = NOP) /\
                   ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) ws))
Proof
  Induct >> simp[inv_ev_ftrace_def, venom_state_fupdcanon] >> rpt gen_tac >> strip_tac >>
  Cases_on `selected h` >> simp[]
  >- (qpat_x_assum `inv_ev_ftrace _ _ _ _ _ s t` mp_tac >>
      simp[Once inv_ev_ftrace_def] >> strip_tac >>
      Cases_on `MEM h.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >> simp[]
      >- (`u = s` by
            (qpat_x_assum `ev_step orc p d fuel C h s = OK u` mp_tac >>
             fs[MEM] >> simp[ev_step_ordinary, step_inst_non_invoke,
                            step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
          first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`, `n`] mp_tac) >>
          fs[MEM, venom_state_fupdcanon]) >>
      fs[MEM] >> simp[Once inv_ev_ftrace_def] >>
      `ev_step orc p d fuel C h (s with vs_inst_idx := n) = OK (u with vs_inst_idx := n)` by
        metis_tac[ev_step_nonterminator_ok_idx] >>
      goal_assum (drule_at Any) >>
      simp[venom_state_fupdcanon] >>
      first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`, `SUC n`] mp_tac) >>
      simp[venom_state_fupdcanon, ADD_CLAUSES]) >>
  Cases_on `h.inst_opcode = NOP` >> simp[]
  >- (simp[Once inv_ev_ftrace_def] >>
      qexistsl_tac [`0`, `s with vs_inst_idx := n`] >>
      simp[ev_step_ordinary, step_inst_non_invoke, step_inst_base_opcode_eqs,
           venom_state_fupdcanon] >>
      first_x_assum (qspecl_then [`s`, `t`, `SUC n`] mp_tac) >>
      fs[ADD_CLAUSES]) >>
  first_x_assum (qspecl_then [`s`, `t`, `n`] mp_tac) >> fs[]
QED

Theorem create_halt_trace_noninvoke_frame:
  !xs s t.
    EVERY (\i. i.inst_opcode <> INVOKE) xs /\
    inv_ev_ftrace orc p d C xs s t ==>
    t.vs_call_entry_fmp = s.vs_call_entry_fmp /\ t.vs_current_bb = s.vs_current_bb
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  `u.vs_call_entry_fmp = s.vs_call_entry_fmp /\ u.vs_current_bb = s.vs_current_bb` by
    (Cases_on `h.inst_opcode = GAS`
     >- gvs[ev_step_def, ev_gas_def, update_var_def, AllCaseEqs()] >>
     gvs[ev_step_ordinary, step_inst_non_invoke] >>
     metis_tac[step_inst_base_preserves_all]) >>
  first_x_assum drule_all >> simp[] >> metis_tac[]
QED

Theorem create_halt_reference_prefix_fields:
  ALL_DISTINCT (sp ++ i::ss) /\ PERM (consumed ++ (a ++ i::b)) (sp ++ i::ss) /\
  EVERY included sp /\ EVERY included consumed /\
  EVERY (\x. ~is_terminator x.inst_opcode) a /\
  (!x z. id_before (sp ++ i::ss) x z /\ id_before (consumed ++ (a ++ i::b)) z x ==>
         dft_gas_swap_pair x z /\ inst_wf x /\ inst_wf z) /\
  inv_ev_ftrace orc p d C (FILTER included (sp ++ i::ss)) s0 u /\
  inv_ev_ftrace orc p d C consumed s0 r /\ inv_memory_observation i.inst_opcode ==>
  ?sr ra.
    inv_ev_ftrace orc p d C sp s0 sr /\
    inv_ev_ftrace orc p d C
       (FILTER (\x. (included x \/ x.inst_opcode = NOP) /\
                    ~MEM x.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) a) r ra /\
    (!op. MEM op i.inst_operands ==> eval_operand op sr = eval_operand op ra) /\
    sr.vs_initial_fmp = ra.vs_initial_fmp /\ sr.vs_current_bb = ra.vs_current_bb /\
    sr.vs_call_entry_fmp = ra.vs_call_entry_fmp /\ sr.vs_call_ctx = ra.vs_call_ctx /\
    LENGTH sr.vs_requests <=
      LENGTH ra.vs_requests +
      LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2])
                (FILTER (\x. ~MEM x (consumed ++ a)) sp)) /\
    (MEM i.inst_opcode [CREATE; CREATE2] ==> sr.vs_outcomes = ra.vs_outcomes)
Proof
  strip_tac >>
  qabbrev_tac `tp = consumed ++ a` >>
  `consumed ++ (a ++ i::b) = tp ++ i::b` by simp[Abbr `tp`, APPEND_ASSOC] >>
  fs[Once (GSYM APPEND_ASSOC)] >>
  `?sr tr mid.
    inv_ev_ftrace orc p d C sp s0 sr /\
    inv_ev_ftrace orc p d C (FILTER included tp) s0 tr /\
    inv_ev_ftrace orc p d C (FILTER (\x. included x /\ MEM x tp) ss) sr mid /\
    inv_ev_ftrace orc p d C (FILTER (\x. ~MEM x tp) sp) tr mid` by
    (irule create_halt_prefix_union >> simp[] >> qexistsl_tac [`i`, `b`, `u`] >> simp[] >> metis_tac[]) >>
  `FILTER included consumed = consumed` by fs[FILTER_EQ_ID, EVERY_MEM] >>
  `?r'. inv_ev_ftrace orc p d C consumed s0 r' /\
        inv_ev_ftrace orc p d C (FILTER included a) r' tr` by
    (qpat_x_assum `inv_ev_ftrace orc p d C (FILTER included tp) s0 tr` mp_tac >>
     qpat_assum `consumed ++ a = tp` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     simp[ FILTER_APPEND_DISTRIB, inv_ev_ftrace_append]) >>
  `r' = r` by metis_tac[create_halt_ftrace_unique] >>
  `inv_ev_ftrace orc p d C (FILTER included a) r tr` by metis_tac[] >>
  qabbrev_tac `ar = FILTER (\x. (included x \/ x.inst_opcode = NOP) /\
                                 ~MEM x.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) a` >>
  qabbrev_tac `ra = tr with vs_inst_idx := r.vs_inst_idx + LENGTH ar` >>
  `inv_ev_ftrace orc p d C ar r ra` by
    (mp_tac (Q.SPECL [`a`, `r`, `tr`, `r.vs_inst_idx`]
       (Q.INST [`selected` |-> `included`] create_halt_reference_splice)) >>
     simp[Abbr `ar`, Abbr `ra`]) >>
  qabbrev_tac `extra = FILTER (\x. included x /\ MEM x tp) ss` >>
  qabbrev_tac `omitted = FILTER (\x. ~MEM x tp) sp` >>
  `EVERY (\x. dft_gas_swap_pair i x /\ inst_wf x) extra /\
   EVERY (\x. dft_gas_swap_pair i x /\ inst_wf x) omitted` by
    (simp[EVERY_MEM, MEM_FILTER, Abbr `extra`, Abbr `omitted`] >> conj_tac
     >- (gen_tac >> strip_tac >>
         `id_before (sp ++ i::ss) i x /\ id_before (tp ++ i::b) x i` by
           simp[dftSsaPreserveTheory.id_before_append, dftSsaPreserveTheory.id_before_cons] >>
         metis_tac[]) >>
     gen_tac >> strip_tac >>
     `MEM x (tp ++ i::b)` by metis_tac[PERM_MEM_EQ, MEM_APPEND] >>
     `x <> i` by (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
     `MEM x b` by metis_tac[MEM, MEM_APPEND] >>
     `id_before (sp ++ i::ss) x i /\ id_before (tp ++ i::b) i x` by
       simp[dftSsaPreserveTheory.id_before_append, dftSsaPreserveTheory.id_before_cons] >>
     metis_tac[dft_gas_swap_pair_sym]) >>
  qexistsl_tac [`sr`, `ra`] >>
  `EVERY (\x. inst_wf x /\ dft_gas_swap_pair x i) extra /\
   EVERY (\x. inst_wf x /\ dft_gas_swap_pair x i) omitted` by
    (fs[EVERY_MEM] >> metis_tac[dft_gas_swap_pair_sym]) >>
  `(!op. MEM op i.inst_operands ==> eval_operand op mid = eval_operand op sr) /\
   (!op. MEM op i.inst_operands ==> eval_operand op mid = eval_operand op tr) /\
   mid.vs_initial_fmp = sr.vs_initial_fmp /\ mid.vs_initial_fmp = tr.vs_initial_fmp` by
    (imp_res_tac inv_ev_trailing_trace_frame >> metis_tac[]) >>
  `EVERY (\x. x.inst_opcode <> INVOKE) extra /\ EVERY (\x. x.inst_opcode <> INVOKE) omitted` by
    (fs[EVERY_MEM] >> metis_tac[inv_crossed_request_opcode]) >>
  imp_res_tac create_halt_trace_noninvoke_frame >>
  imp_res_tac inv_ftrace_call_ctx >>
  mp_tac (Q.SPECL [`extra`, `sr`, `mid`]
    (Q.INST [`obs` |-> `i`, `ctx` |-> `C`] inv_ev_crossed_request_trace)) >>
  impl_tac >- fs[EVERY_MEM] >> strip_tac >>
  mp_tac (Q.SPECL [`omitted`, `tr`, `mid`]
    (Q.INST [`obs` |-> `i`, `ctx` |-> `C`] inv_ev_crossed_request_trace)) >>
  impl_tac >- fs[EVERY_MEM] >> strip_tac >>
  `LENGTH sr.vs_requests <= LENGTH tr.vs_requests +
      LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) omitted)` by
    (qpat_assum `mid.vs_requests = sr.vs_requests ++ _` (mp_tac o AP_TERM ``LENGTH : call_request list -> num``) >>
     qpat_assum `mid.vs_requests = tr.vs_requests ++ _` (mp_tac o AP_TERM ``LENGTH : call_request list -> num``) >>
     simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qpat_x_assum `inv_ev_ftrace orc p d C ar r ra` mp_tac >>
               simp[Abbr `ar`, MEM]) >>
  conj_tac >- (simp[Abbr `ra`, eval_op_inst_idx] >> metis_tac[]) >>
  simp[Abbr `ra`] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- (qpat_x_assum `LENGTH sr.vs_requests <= _` mp_tac >> simp[MEM]) >>
  strip_tac >>
  `FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) extra = [] /\
   FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) omitted = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> fs[EVERY_MEM] >>
     metis_tac[SIMP_RULE (srw_ss()) [MEM] create_halt_swap_after_create]) >>
  fs[MEM]
QED

Theorem create_halt_trace_request_length:
  !xs s t.
    EVERY (\x. ~MEM x.inst_opcode [INVOKE; CALL; STATICCALL; DELEGATECALL]) xs /\
    inv_ev_ftrace orc p d C xs s t ==>
    LENGTH t.vs_requests =
      LENGTH s.vs_requests + LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) xs)
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`] mp_tac) >> simp[] >> strip_tac >>
  Cases_on `MEM h.inst_opcode [CREATE; CREATE2]`
  >- (drule_all inv_ev_create_request_step >> strip_tac >> fs[MEM,ADD_CLAUSES]) >>
  `~MEM h.inst_opcode [INVOKE; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]` by fs[MEM] >>
  drule_all ev_step_request_free >> fs[MEM]
QED

Theorem create_halt_disjoint_prefix_count:
  ALL_DISTINCT xs /\ ALL_DISTINCT ys /\ ALL_DISTINCT allxs /\
  (!x. MEM x xs ==> MEM x allxs /\ ~MEM x ys) /\
  (!x. MEM x ys ==> MEM x allxs) ==>
  LENGTH xs + LENGTH ys <= LENGTH allxs
Proof
  strip_tac >>
  `PERM (xs ++ ys) (FILTER (\x. MEM x (xs ++ ys)) allxs)` by
    (irule PERM_ALL_DISTINCT >> simp[MEM_FILTER, MEM_APPEND, ALL_DISTINCT_APPEND,
                                    FILTER_ALL_DISTINCT] >> metis_tac[]) >>
  drule PERM_LENGTH >> simp[] >> rpt strip_tac >> simp[LENGTH_FILTER_LEQ]
QED

Triviality halt_clip_eval_operands:
  !ops. (!op. MEM op ops ==> eval_operand op s = eval_operand op r) ==>
        eval_operands ops s = eval_operands ops r
Proof
  Induct >> simp[eval_operands_def]
QED

Theorem create_halt_clip_exhalt:
  MEM i.inst_opcode [CREATE; CREATE2] /\
  s.vs_call_ctx = r.vs_call_ctx /\
  (!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op r) /\
  (s.vs_outcomes = [] ==> r.vs_outcomes = []) /\
  ((?u. step_inst_base i s = Abort ExHalt_abort u) \/
   (r.vs_outcomes = [] /\ ?u. step_inst_base i s = OK u)) ==>
  ?u. step_inst_base i r = Abort ExHalt_abort u
Proof
  strip_tac >>
  `eval_operands i.inst_operands s = eval_operands i.inst_operands r` by
    metis_tac[halt_clip_eval_operands] >>
  fs[MEM] >> gvs[] >>
  qpat_x_assum `step_inst_base i s = _` mp_tac >>
  with_opcode_clause simp >>
  simp[AllCaseEqs(), exec_create_abort_iff, dload_exec_create_success_iff, MEM,
       FORALL_AND_THM, DISJ_IMP_THM] >> rpt strip_tac >> gvs[MEM, FORALL_AND_THM] >>
  metis_tac[]
QED
