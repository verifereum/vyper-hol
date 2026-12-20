Theory gasFocusStableReplay
Ancestors
  dftGasInvExtraction dftGasInvTraceOrder dftGasInvInversion dftGasInvFlexibleTrace dftGasInvFuel
  dftRunRel dftScheduleOrder dftSsaPreserve venomExecSemantics
  list sorting arithmetic

(* Moving one omitted head past the selected tail preserves all other orders. *)
Theorem stable_replay_move_head[local]:
  ALL_DISTINCT (h::(selected ++ omitted)) /\
  (!x. MEM x selected ==> dft_gas_swap_pair x h /\ inst_wf x /\ inst_wf h) /\
  inv_ev_ftrace orc p d ctx (h::(selected ++ omitted)) s t ==>
  inv_ev_ftrace orc p d ctx (selected ++ h::omitted) s t
Proof
  strip_tac >> irule inv_ftrace_source_sort >>
  conj_asm1_tac >- fs[ALL_DISTINCT_APPEND] >>
  qexists `h::(selected ++ omitted)` >> simp[] >>
  reverse conj_tac >-
    (simp[PERM_CONS_EQ_APPEND] >> qexistsl [`selected`, `omitted`] >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `~MEM h selected /\ ~MEM h omitted` by fs[] >>
  `z = h` by
    (CCONTR_TAC >>
     `id_before (selected ++ omitted) z x` by
       fs[dftScheduleOrderTheory.id_before_cons] >>
     `id_before (selected ++ h::omitted) z x` by
       fs[dftSsaPreserveTheory.id_before_append, dftScheduleOrderTheory.id_before_cons] >>
     metis_tac[id_before_asym]) >>
  gvs[] >>
  `MEM x selected` by
    (fs[dftSsaPreserveTheory.id_before_append, dftScheduleOrderTheory.id_before_cons] >>
     metis_tac[id_before_mem]) >>
  metis_tac[]
QED

Theorem stable_replay_partition:
  !pre s t. ALL_DISTINCT pre /\
    (!x y. id_before pre x y /\ ~keep x /\ keep y ==>
      dft_gas_swap_pair y x /\ inst_wf y /\ inst_wf x) /\
    inv_ev_ftrace orc p d ctx pre s t ==>
    inv_ev_ftrace orc p d ctx
      (FILTER keep pre ++ FILTER (\x. ~keep x) pre) s t
Proof
  Induct >- simp[] >>
  simp[Once inv_ev_ftrace_def] >> rpt gen_tac >> strip_tac >>
  `!x y. id_before pre x y /\ ~keep x /\ keep y ==>
    dft_gas_swap_pair y x /\ inst_wf y /\ inst_wf x` by
    metis_tac[dftScheduleOrderTheory.id_before_cons] >>
  first_x_assum drule_all >> disch_tac >>
  Cases_on `keep h`
  >- (simp[] >> simp[Once inv_ev_ftrace_def] >> metis_tac[]) >>
  simp[] >> irule stable_replay_move_head >>
  conj_tac >-
    (simp[MEM_FILTER] >> metis_tac[dftScheduleOrderTheory.id_before_cons]) >>
  conj_tac >- fs[ALL_DISTINCT_APPEND, MEM_FILTER, FILTER_ALL_DISTINCT] >>
  simp[Once inv_ev_ftrace_def] >> metis_tac[]
QED

(* Advance the shared trace in both runs, then frame the distinct suffixes. *)
Theorem stable_replay_suffix_observation:
  !shared s. EVERY (\x. dft_gas_swap_pair i x /\ inst_wf x) missing /\
    EVERY (\x. dft_gas_swap_pair i x /\ inst_wf x) extra /\
    inv_ev_ftrace orc p d ctx (shared ++ missing) s u /\
    inv_ev_ftrace orc p d ctx (shared ++ extra) s v ==>
    (!op. MEM op i.inst_operands ==> eval_operand op u = eval_operand op v) /\
    u.vs_initial_fmp = v.vs_initial_fmp
Proof
  Induct
  >- (simp[] >> rpt gen_tac >> strip_tac >>
      `(!op. MEM op i.inst_operands ==> eval_operand op u = eval_operand op s) /\
       u.vs_initial_fmp = s.vs_initial_fmp` by
        (irule inv_ev_trailing_trace_frame >> metis_tac[]) >>
      `(!op. MEM op i.inst_operands ==> eval_operand op v = eval_operand op s) /\
       v.vs_initial_fmp = s.vs_initial_fmp` by
        (irule inv_ev_trailing_trace_frame >> metis_tac[]) >>
      metis_tac[]) >>
  simp[inv_ev_ftrace_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `ev_step _ _ _ _ _ _ _ = OK _` mp_tac >>
  rename1 `ev_step orc p d f ctx inst s = OK a` >> disch_tac >>
  rename1 `ev_step orc p d g ctx inst s = OK b` >>
  `ev_step orc p d (f + g) ctx inst s = OK a` by
    (irule ev_step_fuel_extend >> simp[]) >>
  `ev_step orc p d (g + f) ctx inst s = OK b` by
    (irule ev_step_fuel_extend >> simp[]) >>
  `a = b` by metis_tac[ADD_COMM, venomExecSemanticsTheory.exec_result_11] >>
  gvs[] >> metis_tac[]
QED
