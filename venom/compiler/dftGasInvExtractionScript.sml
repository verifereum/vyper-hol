Theory dftGasInvExtraction
Ancestors
  o2UnitShapeDefs dftGasInvTraceOrder
  dftGasInvCreateCrossing[qualified,ignore_grammar]
  dftCreateHaltPrefix[qualified,ignore_grammar]
  dftGasInvInversion dftGasInvFlexibleTrace dftGasInvResidualTrace dftGasInvCrossingProbe
  dftGasInvSSAProbe dftGasInvOracleFrame dftGasOracleDefs dftStaticAbortTrace
  dftRunRel dftScheduleOrder dftCorrectness dftAvailability dftBlockSim dftStructural
  venomExecSemantics venomInst venomState list rich_list pred_set sorting
  dftSsaPreserve dftPermSim venomWf dftWf
  staticAbortDefs dftGasInvCreateStop dftGasInvStaticResidualHalt dftGasSimLocalBoundary

Theorem inv_completed_order_source:
  id_before (srcpre ++ FILTER pred srcpost) x z ==>
  id_before (srcpre ++ obs::srcpost) x z
Proof
  simp[dftSsaPreserveTheory.id_before_append,
       dftSsaPreserveTheory.id_before_cons, MEM_FILTER] >>
  metis_tac[dftRunRelTheory.dft_id_before_filter]
QED

Theorem inv_lookup_completed_sort:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  inv_ev_ftrace orc p d ctx
    (consumed ++ FILTER (\i. ~MEM i consumed) srcpre) s t ==>
  inv_ev_ftrace orc p d ctx
    (srcpre ++ FILTER (\i. MEM i consumed) srcpost) s t
Proof
  strip_tac >>
  `ALL_DISTINCT (consumed ++ obs::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `EVERY (\i. MEM i (srcpre ++ srcpost)) consumed` by
    (gvs[ALL_DISTINCT_APPEND, EVERY_MEM] >> rpt strip_tac >>
     drule PERM_MEM_EQ >> disch_then (qspec_then `i` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `ALL_DISTINCT (srcpre ++ srcpost)` by gvs[ALL_DISTINCT_APPEND] >>
  `PERM (consumed ++ FILTER (\i. ~MEM i consumed) srcpre)
        (srcpre ++ FILTER (\i. MEM i consumed) srcpost)` by
    (irule inv_completed_prefix_perm >> gvs[ALL_DISTINCT_APPEND]) >>
  irule inv_ftrace_source_sort >> conj_tac
  >- (gvs[ALL_DISTINCT_APPEND] >>
      simp[ALL_DISTINCT_APPEND, FILTER_ALL_DISTINCT, MEM_FILTER] >> metis_tac[]) >>
  qexists_tac `consumed ++ FILTER (\i. ~MEM i consumed) srcpre` >>
  simp[] >> ntac 2 gen_tac >> strip_tac >>
  `id_before (srcpre ++ obs::srcpost) x z` by
    metis_tac[inv_completed_order_source] >>
  `id_before (consumed ++ obs::later) z x` by
    metis_tac[inv_completion_inversion] >>
  `MEM x (srcpre ++ obs::srcpost) /\ MEM z (srcpre ++ obs::srcpost)` by
    metis_tac[id_before_def, EL_MEM, arithmeticTheory.LESS_TRANS] >>
  `id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id z.inst_id /\
   id_before (MAP (\i. i.inst_id) bb'.bb_instructions) z.inst_id x.inst_id` by
    (`id_before (MAP (\i. i.inst_id) (srcpre ++ obs::srcpost))
        x.inst_id z.inst_id /\
      id_before (MAP (\i. i.inst_id) (consumed ++ obs::later))
        z.inst_id x.inst_id` by
       metis_tac[dftSsaPreserveTheory.id_before_map] >>
     asm_rewrite_tac[MAP_APPEND] >>
     metis_tac[id_before_append_right, MAP_APPEND]) >>
  `MEM x bb.bb_instructions /\ MEM z bb.bb_instructions /\
   ~is_pseudo x.inst_opcode /\ ~is_pseudo z.inst_opcode` by
    (asm_rewrite_tac[MEM_APPEND] >> fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all inv_lookup_inversion_swap >> simp[]
QED

Triviality inv_lookup_unordered_predecessor_swaps:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) ==>
  EVERY (\x. ~is_terminator x.inst_opcode /\ ~dft_must_order x obs /\
              dft_gas_swap_pair x obs)
    (FILTER (\i. ~MEM i consumed) srcpre)
Proof
  strip_tac >> simp[EVERY_MEM, MEM_FILTER] >> gen_tac >> strip_tac >>
  `MEM x bb.bb_instructions /\ MEM obs bb.bb_instructions /\
   ~is_pseudo x.inst_opcode /\ ~is_pseudo obs.inst_opcode` by
    (fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  `x <> obs` by (gvs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `MEM x later` by
    (drule PERM_MEM_EQ >> disch_then (qspec_then `x` mp_tac) >> simp[]) >>
  `id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id obs.inst_id /\
   id_before (MAP (\i. i.inst_id) bb'.bb_instructions) obs.inst_id x.inst_id` by
    (asm_rewrite_tac[MAP_APPEND] >>
     simp[dftSsaPreserveTheory.id_before_append,
          dftSsaPreserveTheory.id_before_cons, MEM_MAP] >> metis_tac[]) >>
  drule_all inv_lookup_block_contract >> strip_tac >>
  drule_all dft_fn_rel_lookup_order >> strip_tac >>
  `~dft_must_order x obs` by metis_tac[dft_inversion_not_must_order] >>
  drule_all inv_lookup_inversion_swap >> simp[dft_gas_swap_pair_def]
QED

Theorem inv_lookup_unordered_predecessors:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) ==>
  EVERY (\x. ~is_terminator x.inst_opcode /\ ~dft_must_order x obs)
    (FILTER (\i. ~MEM i consumed) srcpre)
Proof
  strip_tac >>
  drule_all inv_lookup_unordered_predecessor_swaps >>
  simp[EVERY_CONJ]
QED

Theorem inv_lookup_missing_predecessors_at:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (inst_shape_ok_at shape) bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) ==>
  EVERY (\x. inst_shape_ok_at shape x /\ ~is_terminator x.inst_opcode /\
    ~dft_must_order x obs) (FILTER (\i. ~MEM i consumed) srcpre)
Proof
  strip_tac >> drule_all inv_lookup_unordered_predecessors >>
  simp[EVERY_CONJ] >> disch_tac >>
  simp[EVERY_MEM, MEM_FILTER] >>
  fs[EVERY_MEM] >> metis_tac[MEM_APPEND]
QED

Theorem inv_lookup_missing_predecessors:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) ==>
  EVERY (\x. inst_shape_ok x /\ ~is_terminator x.inst_opcode /\
    ~dft_must_order x obs) (FILTER (\i. ~MEM i consumed) srcpre)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [inst_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inv_lookup_missing_predecessors_at))
QED

Theorem inv_lookup_missing_create_stop:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  FILTER (\i. ~MEM i consumed) srcpre = done ++ create::undone /\
  inv_ev_trace orc p d 0 ctx done sT stopped /\
  MEM create.inst_opcode [CREATE; CREATE2] /\
  ev_step orc p d 0 ctx create stopped =
    Abort ExHalt_abort (halt_state (set_returndata [] stopped)) ==>
  ?pre rest sH. srcpre = pre ++ create::rest /\
    inv_ev_ftrace orc p d ctx pre s0 sH /\
    FILTER (\i. ~MEM i consumed) pre = done /\
    sH.vs_requests = stopped.vs_requests /\
    ev_step orc p d 0 ctx create sH =
      Abort ExHalt_abort (halt_state (set_returndata [] sH))
Proof
  strip_tac >>
  `?pre rest. srcpre = pre ++ create::rest /\
    FILTER (\i. ~MEM i consumed) pre = done /\ ~MEM create consumed` by
    (qpat_x_assum `FILTER _ srcpre = done ++ create::undone` mp_tac >>
     simp[Once FILTER_EQ_APPEND] >>
     disch_then (qx_choosel_then [`prefix`, `tail`] strip_assume_tac) >>
     qpat_x_assum `FILTER _ tail = create::undone` mp_tac >>
     simp[Once FILTER_EQ_CONS] >>
     disch_then (qx_choosel_then [`skipped`, `after`] strip_assume_tac) >>
     qexistsl_tac [`prefix ++ skipped`, `after`] >>
     simp[FILTER_APPEND_DISTRIB, APPEND_ASSOC]) >>
  `inv_ev_ftrace orc p d ctx (consumed ++ FILTER (\i. ~MEM i consumed) pre)
     s0 stopped` by metis_tac[inv_ev_trace_ftrace, inv_ev_ftrace_append] >>
  (* Carry the abort tag through the swaps. Recover the state at the source cut. *)
  `?w. step_inst_base create stopped = Abort ExHalt_abort w` by
    gvs[ev_step_ordinary, step_inst_non_invoke] >>
  `?sH. inv_ev_ftrace orc p d ctx pre s0 sH /\
     sH.vs_requests = stopped.vs_requests /\
     ?w. step_inst_base create sH = Abort ExHalt_abort w` by
    (irule halt_source_prefix_stop >> conj_tac >- metis_tac[] >>
     asm_simp_tac bool_ss [] >>
     qexistsl_tac [`bb`, `bb'`, `consumed`, `fn`, `fn'`, `obs::later`, `name`, `pseudos`,
        `rest ++ obs::srcpost`] >>
     `srcpre ++ obs::srcpost = pre ++ create::(rest ++ obs::srcpost)` by
       (asm_rewrite_tac[] >> pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
     pop_assum (fn eq => PURE_REWRITE_TAC [GSYM eq]) >> simp[]) >>
  qexistsl_tac [`pre`, `rest`, `sH`] >> simp[] >>
  drule_all inv_create_exhalt_from_base >> simp[]
QED

Triviality inv_lookup_crossed_create_request:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (done ++ after) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (done ++ after) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ later) /\
  ALL_DISTINCT (done ++ after) /\ PERM (consumed ++ later) (done ++ after) /\
  inv_memory_observation obs.inst_opcode /\
  EVERY (\i. dft_gas_swap_pair i obs) (FILTER (\i. ~MEM i consumed) done) /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_ev_ftrace orc p d ctx (FILTER (\i. ~MEM i consumed) done) sT stopped /\
  inv_ev_ftrace orc p d ctx done s0 sH /\
  stopped.vs_requests = sH.vs_requests /\
  LENGTH sT.vs_requests <= k /\ k < LENGTH sH.vs_requests ==>
  ?pre y tail sy u. done = pre ++ y::tail /\
    inv_ev_ftrace orc p d ctx pre s0 sy /\
    MEM y.inst_opcode [CREATE; CREATE2] /\ LENGTH sy.vs_requests = k /\
    ev_step orc p d 0 ctx y sy = OK u /\ k < LENGTH u.vs_requests
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`FILTER (\i. ~MEM i consumed) done`, `sT`, `stopped`]
    dftGasInvCreateCrossingTheory.inv_ev_crossed_create_request) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qx_choosel_then [`before_y`, `y`, `after_y`, `cut`] strip_assume_tac) >>
  `?pre tail. done = pre ++ y::tail /\
     FILTER (\i. ~MEM i consumed) pre = before_y /\ ~MEM y consumed` by
    (qpat_x_assum `FILTER _ done = before_y ++ _` mp_tac >>
     simp[Once FILTER_EQ_APPEND] >>
     disch_then (qx_choosel_then [`prefix`, `suffix`] strip_assume_tac) >>
     qpat_x_assum `FILTER _ suffix = y::after_y` mp_tac >>
     simp[Once FILTER_EQ_CONS] >>
     disch_then (qx_choosel_then [`skipped`, `tail`] strip_assume_tac) >>
     qexistsl_tac [`prefix ++ skipped`, `tail`] >>
     simp[FILTER_APPEND_DISTRIB, APPEND_ASSOC]) >>
  `inv_ev_ftrace orc p d ctx (consumed ++ FILTER (\i. ~MEM i consumed) pre) s0 cut` by
    (simp[inv_ev_ftrace_append] >> qexists_tac `sT` >> simp[]) >>
  `?sy. inv_ev_ftrace orc p d ctx pre s0 sy /\ sy.vs_requests = cut.vs_requests` by
    (mp_tac (Q.INST [`C` |-> `ctx`, `a` |-> `pre`, `x` |-> `y`,
               `rest` |-> `tail ++ after`, `ps` |-> `pseudos`, `u` |-> `cut`]
       inv_lookup_crossed_create_prefix) >>
     `pre ++ y::(tail ++ after) = done ++ after` by simp[APPEND_ASSOC] >>
     asm_simp_tac bool_ss [] >> metis_tac[]) >>
  qpat_x_assum `inv_ev_ftrace orc p d ctx done s0 sH` mp_tac >>
  asm_rewrite_tac[inv_ev_ftrace_append] >>
  disch_then (qx_choose_then `sy'` strip_assume_tac) >>
  `sy' = sy` by metis_tac[dftCreateHaltPrefixTheory.create_halt_ftrace_unique] >>
  qpat_x_assum `inv_ev_ftrace orc p d ctx (y::tail) sy' sH` mp_tac >>
  simp[Once inv_ev_ftrace_def] >>
  disch_then (qx_choosel_then [`fuel`, `u`] strip_assume_tac) >>
  `ev_step orc p d 0 ctx y sy = OK u` by
    (`y.inst_opcode <> INVOKE` by fs[MEM] >>
     metis_tac[inv_ev_noninvoke_fuel]) >>
  qexistsl_tac [`pre`, `y`, `tail`, `sy`, `u`] >> asm_simp_tac bool_ss [] >>
  drule_all dftGasInvCreateCrossingTheory.inv_ev_create_request_step >> strip_tac >> fs[]
QED

Theorem inv_lookup_normalized_observation_core:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\
  (~s0.vs_call_ctx.cc_static \/
   EVERY (\x. ~static_abort_terminal_opcode x.inst_opcode) srcpre) /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_memory_observation obs.inst_opcode ==>
  (?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp /\
    ?u. inv_ev_trace orc p d 0 ctx (FILTER (\i. ~MEM i consumed) srcpre) sT u) \/
  (?done create rest sH.
    srcpre = done ++ create::rest /\
    inv_ev_ftrace orc p d ctx done s0 sH /\
    MEM create.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d 0 ctx create sH =
      Abort ExHalt_abort (halt_state (set_returndata [] sH)) /\
    (?extra. sH.vs_requests = sT.vs_requests ++ extra /\
       LENGTH extra =
         LENGTH (FILTER (\i. ~MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) done)) /\
    !k. LENGTH sT.vs_requests <= k /\ k < LENGTH sH.vs_requests ==>
      ?pre y tail sy u.
        done = pre ++ y::tail /\ inv_ev_ftrace orc p d ctx pre s0 sy /\
        MEM y.inst_opcode [CREATE; CREATE2] /\ LENGTH sy.vs_requests = k /\
        ev_step orc p d 0 ctx y sy = OK u /\ k < LENGTH u.vs_requests)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (consumed ++ obs::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `ALL_DISTINCT consumed /\ ~MEM obs consumed` by
    (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `EVERY (\i. MEM i (srcpre ++ obs::srcpost)) consumed` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >>
     drule PERM_MEM_EQ >> disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `wf_function fn /\ wf_ssa fn` by metis_tac[dft_fn_rel_def] >>
  drule_all inv_lookup_block_contract >> strip_tac >>
  drule_all inv_lookup_missing_predecessors >> strip_tac >>
  `sT.vs_call_ctx = s0.vs_call_ctx` by metis_tac[inv_ftrace_call_ctx] >>
  qabbrev_tac `missing = FILTER (\i. ~MEM i consumed) srcpre` >>
  SUBGOAL_THEN
    ``~sT.vs_call_ctx.cc_static \/
       EVERY (\x. ~static_abort_terminal_opcode x.inst_opcode) missing`` assume_tac
  >- (fs[Abbr `missing`, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `dft_remaining_inv fn bb
     (missing ++ obs::FILTER (\i. ~MEM i consumed) srcpost) sT` by
    (drule_all inv_ftrace_remaining >> simp[FILTER_APPEND_DISTRIB, Abbr `missing`]) >>
  SUBGOAL_THEN
   ``(?done create rest stopped. missing = done ++ create::rest /\
     inv_ev_trace orc p d 0 ctx done sT stopped /\
     MEM create.inst_opcode [CREATE; CREATE2] /\
     ev_step orc p d 0 ctx create stopped =
       Abort ExHalt_abort (halt_state (set_returndata [] stopped))) \/
   (?u. inv_ev_trace orc p d 0 ctx missing sT u /\
     !op. MEM op obs.inst_operands ==> eval_operand op u = eval_operand op sT)`` assume_tac
  >- (Cases_on `sT.vs_call_ctx.cc_static`
     >- (drule_at (Pat `dft_remaining_inv _ _ _ _`)
           inv_remaining_trace_extension_static_or_create_halt >>
         fs[Abbr `missing`] >> metis_tac[]) >>
     drule_at (Pat `dft_remaining_inv _ _ _ _`) inv_remaining_trace_extension >>
     fs[Abbr `missing`] >> metis_tac[]) >>
  pop_assum
    (DISJ_CASES_THEN2
      (qx_choosel_then [`done`, `create`, `rest`, `stopped`]
        (map_every assume_tac o CONJUNCTS))
      (qx_choose_then `u` (map_every assume_tac o CONJUNCTS)))
  >- (disj2_tac >>
      qpat_x_assum `Abbrev (missing = _)`
        (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
      drule_all inv_lookup_missing_create_stop >>
      disch_then (qx_choosel_then [`pre`, `after`, `sH`] strip_assume_tac) >>
      `EVERY (\i. dft_gas_swap_pair i obs) done` by
        (drule_all inv_lookup_unordered_predecessor_swaps >>
         qpat_assum `FILTER _ srcpre = done ++ _` (fn eq => PURE_REWRITE_TAC [eq]) >>
         simp[EVERY_APPEND, EVERY_CONJ]) >>
      `inv_ev_ftrace orc p d ctx done sT stopped` by
        metis_tac[inv_ev_trace_ftrace] >>
      mp_tac (Q.SPECL [`done`, `sT`, `stopped`]
        dftGasInvCreateCrossingTheory.inv_ev_crossed_request_trace) >>
      asm_simp_tac bool_ss [] >>
      disch_then (qx_choose_then `extra` strip_assume_tac) >>
      qexistsl_tac [`pre`, `create`, `after`, `sH`] >>
      asm_simp_tac bool_ss [] >> conj_tac
      >- (qexists_tac `extra` >> asm_simp_tac bool_ss [] >>
          qpat_assum `FILTER _ pre = done` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
          simp[FILTER_FILTER, CONJ_COMM]) >>
      gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      mp_tac (Q.INST [`done` |-> `pre`, `after` |-> `create::(after ++ obs::srcpost)`,
                 `later` |-> `obs::later`, `obs` |-> `obs`]
        inv_lookup_crossed_create_request) >>
      `pre ++ create::(after ++ obs::srcpost) = srcpre ++ obs::srcpost` by simp[APPEND_ASSOC] >>
      asm_simp_tac bool_ss [] >> metis_tac[]) >>
  disj1_tac >>
  `inv_ev_ftrace orc p d ctx (consumed ++ FILTER (\i. ~MEM i consumed) srcpre) s0 u` by
    (simp[inv_ev_ftrace_append] >> qexists_tac `sT` >> simp[] >>
     irule inv_ev_trace_ftrace >> qexists_tac `0` >> fs[Abbr `missing`]) >>
  drule_all inv_lookup_completed_sort >>
  simp[inv_ev_ftrace_append] >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d ctx srcpre s0 sS` >>
  `EVERY (\z. MEM z bb.bb_instructions /\ ~is_pseudo z.inst_opcode /\
     id_before (MAP (\i. i.inst_id) bb.bb_instructions) obs.inst_id z.inst_id /\
     id_before (MAP (\i. i.inst_id) bb'.bb_instructions) z.inst_id obs.inst_id)
     (FILTER (\i. MEM i consumed) srcpost)` by
    (simp[EVERY_MEM, MEM_FILTER] >> gen_tac >> strip_tac >>
     `MEM z bb.bb_instructions /\ ~is_pseudo z.inst_opcode` by
       (fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
     asm_rewrite_tac[MAP_APPEND] >>
     simp[dftSsaPreserveTheory.id_before_append,
          dftSsaPreserveTheory.id_before_cons, MEM_MAP] >> metis_tac[]) >>
  `MEM obs bb.bb_instructions /\ ~is_pseudo obs.inst_opcode` by
    (fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  drule_all inv_lookup_trailing_trace_frame >> strip_tac >>
  qexists_tac `sS` >>
  `inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS` by
    (qspecl_then [`srcpre`, `pseudos`, `s0`, `sS`] mp_tac
       (Q.INST [`b` |-> `obs::srcpost`] inv_ev_ftrace_slice) >>
     simp[APPEND_ASSOC]) >>
  qpat_assum `inv_ev_ftrace _ _ _ _ srcpre s0 sS`
    (mp_tac o MATCH_MP inv_ev_ftrace_idx) >> simp[] >>
  strip_tac >> conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[inv_ev_ftrace_initial_fmp, inv_ev_trace_ftrace] >>
  qexists_tac `u` >> fs[Abbr `missing`]
QED

Theorem inv_lookup_normalized_observation:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\ ~s0.vs_call_ctx.cc_static /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_memory_observation obs.inst_opcode ==>
  (?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp) \/
  (?done create rest sH.
    srcpre = done ++ create::rest /\
    inv_ev_ftrace orc p d ctx done s0 sH /\
    MEM create.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d 0 ctx create sH =
      Abort ExHalt_abort (halt_state (set_returndata [] sH)))
Proof
  strip_tac >>
  mp_tac inv_lookup_normalized_observation_core >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  metis_tac[]
QED

Theorem inv_lookup_normalized_observation_success:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_memory_observation obs.inst_opcode /\
  inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS ==>
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp
Proof
  strip_tac >>
  `inv_ev_ftrace orc p d ctx srcpre s0 sS` by
    (qspecl_then [`srcpre`, `pseudos`, `s0`, `sS`] mp_tac
       (Q.INST [`b` |-> `obs::srcpost`] inv_ev_ftrace_slice) >>
     simp[APPEND_ASSOC]) >>
  mp_tac inv_lookup_normalized_observation_core >>
  impl_tac
  >- (asm_rewrite_tac[] >>
      metis_tac[inv_static_ftrace_no_writes]) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choose_then `other` (map_every assume_tac o CONJUNCTS))
    (qx_choosel_then [`done`, `create`, `rest`, `sH`]
      (map_every assume_tac o CONJUNCTS)))
  >- (`other = sS` by
        (irule dftGasInvPrefixRunTheory.inv_ev_prefix_unique >>
         goal_assum (drule_at Any) >> simp[]) >>
      gvs[]) >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ srcpre s0 sS` mp_tac >>
  asm_rewrite_tac[inv_ev_ftrace_append] >> strip_tac >>
  rename1 `inv_ev_ftrace _ _ _ _ (create::rest) other sS` >>
  `bb.bb_instructions = pseudos ++ done ++ (create::rest ++ obs::srcpost)` by
    simp[APPEND_ASSOC] >>
  `!t. inv_ev_ftrace orc p d ctx done s0 t <=>
   inv_ev_prefix orc p d ctx bb (LENGTH done) s0 t` by
    (gen_tac >> irule inv_ev_ftrace_slice >>
     qexistsl_tac [`pseudos`, `create::rest ++ obs::srcpost`] >> simp[]) >>
  `other = sH` by metis_tac[dftGasInvPrefixRunTheory.inv_ev_prefix_unique] >>
  `create.inst_opcode <> INVOKE` by (fs[] >> gvs[]) >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ (create::rest) other sS` mp_tac >>
  simp[Once inv_ev_ftrace_def] >>
  disch_then (qx_choosel_then [`fuel`, `out`] strip_assume_tac) >>
  `ev_step orc p d fuel ctx create other =
   ev_step orc p d 0 ctx create other` by (irule inv_ev_noninvoke_fuel >> simp[]) >>
  gvs[]
QED

Theorem inv_lookup_scheduled_observation:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  bb'.bb_instructions = pseudos ++ (scheduled ++ targetobs::targetpost) /\
  targetobs.inst_id = obs.inst_id /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\ ~s0.vs_call_ctx.cc_static /\
  inv_ev_ftrace orc p d ctx scheduled s0 sT /\
  inv_memory_observation obs.inst_opcode ==>
  (?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp) \/
  (?done create rest sH.
    srcpre = done ++ create::rest /\
    inv_ev_ftrace orc p d ctx done s0 sH /\
    MEM create.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d 0 ctx create sH =
      Abort ExHalt_abort (halt_state (set_returndata [] sH)))
Proof
  strip_tac >>
  drule_all inv_lookup_scheduled_observation_normalize >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d ctx originals s0 sT` >>
  irule inv_lookup_normalized_observation >>
  simp[] >> qexists_tac `bb'` >> qexists_tac `originals` >>
  goal_assum (drule_at Any) >> simp[MAP_APPEND] >>
  qexistsl [`fn`, `fn'`, `name`] >> fs[EVERY_APPEND]
QED
