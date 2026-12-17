Theory dftCreatePrefixFields
Ancestors
  dftCreateHaltPrefix dftCreateHaltSchedule dftGasInvRequestFields
  dftGasInvCrossingProbe dftGasInvFlexibleTrace dftGasOracleDefs dftRunRel
  dftScheduleOrder dftSsaPreserve venomEffects venomInst venomState opcodeClass
  list sorting pred_set

Triviality create_swap_crossed_fields:
  MEM c.inst_opcode [CREATE; CREATE2] /\
  EVERY (λx. dft_gas_swap_pair c x) xs /\
  inv_ev_ftrace orc p d C xs s t ==>
  t.vs_memory = s.vs_memory /\ t.vs_accounts = s.vs_accounts /\
  t.vs_transient = s.vs_transient /\
  t.vs_requests = s.vs_requests /\ t.vs_outcomes = s.vs_outcomes
Proof
  strip_tac >>
  `is_ext_call_op c.inst_opcode` by fs[MEM, is_ext_call_op_def] >>
  mp_tac (Q.SPECL [`xs`,`s`,`t`]
    (Q.INST [`obs` |-> `c`] inv_ev_ftrace_request_fields)) >>
  simp[] >> impl_tac >- suspend "crossed" >>
  simp[]
QED

Resume create_swap_crossed_fields[crossed]:
  simp[EVERY_MEM] >> qx_gen_tac `x` >> strip_tac >>
  `dft_gas_swap_pair c x` by fs[EVERY_MEM] >>
  drule_all_then strip_assume_tac create_halt_swap_after_create >>
  qpat_x_assum `dft_gas_swap_pair c x` mp_tac >>
  simp[dft_gas_swap_pair_def, is_alloca_op_def] >>
  strip_tac >> conj_tac >- metis_tac[is_alloca_op_def] >>
  disj2_tac >>
  `Eff_MEMORY IN read_effects c.inst_opcode` by
    fs[MEM, read_effects_def, all_effects_def] >>
  `read_effects c.inst_opcode <> empty_effects` by metis_tac[empty_effects_def, NOT_IN_EMPTY] >>
  qpat_x_assum `effects_independent _ _` mp_tac >>
  gvs[effects_independent_def, dft_must_order_def, empty_effects_def]
QED

Finalise create_swap_crossed_fields[local]

Theorem prefix_create_fields:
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
    (MEM i.inst_opcode [CREATE; CREATE2] ==>
       sr.vs_outcomes = ra.vs_outcomes /\ sr.vs_requests = ra.vs_requests /\
       sr.vs_memory = ra.vs_memory /\ sr.vs_accounts = ra.vs_accounts /\
       sr.vs_transient = ra.vs_transient)
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  drule_all_then (qx_choosel_then [`sr`, `ra`] strip_assume_tac)
    create_halt_reference_prefix_fields >>
  qexistsl [`sr`, `ra`] >> ASM_REWRITE_TAC [] >> disch_tac >>
  qabbrev_tac `tp = consumed ++ a` >>
  `consumed ++ (a ++ i::b) = tp ++ i::b` by simp[Abbr `tp`, APPEND_ASSOC] >>
  fs[Once (GSYM APPEND_ASSOC)] >>
  `?sr' tr mid.
    inv_ev_ftrace orc p d C sp s0 sr' /\
    inv_ev_ftrace orc p d C (FILTER included tp) s0 tr /\
    inv_ev_ftrace orc p d C (FILTER (λx. included x /\ MEM x tp) ss) sr' mid /\
    inv_ev_ftrace orc p d C (FILTER (λx. ~MEM x tp) sp) tr mid` by
    (irule create_halt_prefix_union >> simp[] >>
     qexistsl [`i`, `b`, `u`] >> simp[] >> metis_tac[]) >>
  `sr' = sr` by metis_tac[create_halt_ftrace_unique] >>
  `FILTER included consumed = consumed` by fs[FILTER_EQ_ID, EVERY_MEM] >>
  `?r'. inv_ev_ftrace orc p d C consumed s0 r' /\
        inv_ev_ftrace orc p d C (FILTER included a) r' tr` by
    (qpat_x_assum `inv_ev_ftrace orc p d C (FILTER included tp) s0 tr` mp_tac >>
     qpat_assum `consumed ++ a = tp` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     simp[FILTER_APPEND_DISTRIB, FILTER_EQ_ID, inv_ev_ftrace_append]) >>
  `r' = r` by metis_tac[create_halt_ftrace_unique] >>
  qabbrev_tac `ar = FILTER (λx. (included x \/ x.inst_opcode = NOP) /\
                                 ~MEM x.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) a` >>
  `inv_ev_ftrace orc p d C ar r
    (tr with vs_inst_idx := r.vs_inst_idx + LENGTH ar)` by
    (mp_tac (Q.SPECL [`a`, `r`, `tr`, `r.vs_inst_idx`]
       (Q.INST [`selected` |-> `included`] create_halt_reference_splice)) >>
     simp[Abbr `ar`] >> metis_tac[]) >>
  `ra = tr with vs_inst_idx := r.vs_inst_idx + LENGTH ar` by
    (irule create_halt_ftrace_unique >>
     qexistsl [`C`, `d`, `orc`, `p`, `r`, `ar`] >>
     simp[Abbr `ar`, MEM] >> fs[Abbr `ar`, MEM]) >>
  `EVERY (λx. dft_gas_swap_pair i x) (FILTER (λx. included x /\ MEM x tp) ss) /\
   EVERY (λx. dft_gas_swap_pair i x) (FILTER (λx. ~MEM x tp) sp)` by
    (simp[EVERY_MEM, MEM_FILTER] >> conj_tac
     >- (gen_tac >> strip_tac >>
         `id_before (sp ++ i::ss) i x /\ id_before (tp ++ i::b) x i` by
           simp[id_before_append, id_before_cons] >>
         metis_tac[]) >>
     gen_tac >> strip_tac >>
     `MEM x (tp ++ i::b)` by metis_tac[PERM_MEM_EQ, MEM_APPEND] >>
     `x <> i` by (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
     `MEM x b` by metis_tac[MEM, MEM_APPEND] >>
     `id_before (sp ++ i::ss) x i /\ id_before (tp ++ i::b) i x` by
       simp[id_before_append, id_before_cons] >>
     metis_tac[dft_gas_swap_pair_sym]) >>
  mp_tac (Q.INST [`c` |-> `i`, `xs` |-> `FILTER (λx. included x /\ MEM x tp) ss`,
    `s` |-> `sr'`, `t` |-> `mid`] create_swap_crossed_fields) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (Q.INST [`c` |-> `i`, `xs` |-> `FILTER (λx. ~MEM x tp) sp`,
    `s` |-> `tr`, `t` |-> `mid`] create_swap_crossed_fields) >>
  impl_tac >- simp[] >> strip_tac >>
  gvs[]
QED
