Theory gasFocusHistoricalReplay
Ancestors
  dftGasInvExtraction dftGasInvTraceOrder dftGasInvInversion dftGasInvFlexibleTrace
  dftGasInvPrefixRun dftGasInvReachSlice dftGasNativePrefixReplay
  dftGasInvOracleFrame dftGasInvFuel dftGasFromListTraceDefs dftIndexedExec gasOracleReplay
  dftRunRel dftScheduleOrder dftStructural dftSsaPreserve dftCorrectness dftWf
  venomExecSemantics venomState venomInst list rich_list sorting arithmetic
  gasFocusStableReplay

(* Compare two successful prefixes by sorting the shared instructions first.
   Neither residual trace changes the observed instruction's operands. *)
Theorem historical_normalized_observation[local]:
  ALL_DISTINCT (pre ++ i::post) /\
  PERM (consumed ++ i::later) (pre ++ i::post) /\
  (!x y. id_before (pre ++ i::post) x y /\
    id_before (consumed ++ i::later) y x ==>
      dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y) /\
  inv_ev_ftrace orc p d ctx pre s0 u /\
  inv_ev_ftrace orc p d ctx consumed s0 v ==>
  (!op. MEM op i.inst_operands ==> eval_operand op u = eval_operand op v) /\
  u.vs_initial_fmp = v.vs_initial_fmp
Proof
  strip_tac >>
  `ALL_DISTINCT (consumed ++ i::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `!x. MEM x consumed \/ x = i \/ MEM x later <=>
        MEM x pre \/ x = i \/ MEM x post` by (drule PERM_MEM_EQ >> simp[]) >>
  `ALL_DISTINCT consumed /\ ~MEM i consumed /\ ~MEM i pre /\
   ALL_DISTINCT pre /\ ALL_DISTINCT (pre ++ post)` by (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `!x. MEM x pre /\ ~MEM x consumed ==> MEM x later` by metis_tac[] >>
  qabbrev_tac `shared = FILTER (\x. MEM x consumed) pre` >>
  qabbrev_tac `missing = FILTER (\x. ~MEM x consumed) pre` >>
  qabbrev_tac `extra = FILTER (\x. MEM x consumed) post` >>
  `ALL_DISTINCT (shared ++ extra) /\ PERM consumed (shared ++ extra)` by
    (simp[Abbr `shared`, Abbr `extra`, GSYM FILTER_APPEND_DISTRIB, FILTER_ALL_DISTINCT] >>
     irule PERM_ALL_DISTINCT >> simp[MEM_FILTER, FILTER_ALL_DISTINCT] >> metis_tac[]) >>
  `inv_ev_ftrace orc p d ctx (shared ++ missing) s0 u` by
    (simp[Abbr `shared`, Abbr `missing`] >>
     ho_match_mp_tac stable_replay_partition >> simp[] >>
     rpt gen_tac >> strip_tac >> rename1 `id_before pre x y` >>
     `MEM x later` by metis_tac[dftScheduleOrderTheory.id_before_mem] >>
     `id_before (pre ++ i::post) x y /\ id_before (consumed ++ i::later) y x` by
       simp[dftSsaPreserveTheory.id_before_append] >>
     metis_tac[dft_gas_swap_pair_sym]) >>
  `inv_ev_ftrace orc p d ctx (shared ++ extra) s0 v` by
    (irule inv_ftrace_source_sort >> simp[] >> qexists `consumed` >> simp[] >>
     rpt gen_tac >> strip_tac >>
     `id_before (pre ++ i::post) x z` by
       (`id_before (pre ++ post) x z` by
          (irule dftRunRelTheory.dft_id_before_filter >> qexists `\x. MEM x consumed` >>
           simp[Abbr `shared`, Abbr `extra`, FILTER_APPEND_DISTRIB]) >>
        fs[dftSsaPreserveTheory.id_before_append, dftScheduleOrderTheory.id_before_cons]) >>
     `id_before (consumed ++ i::later) z x` by simp[dftSsaPreserveTheory.id_before_append] >>
     metis_tac[]) >>
  `EVERY (\x. dft_gas_swap_pair i x /\ inst_wf x) missing /\
   EVERY (\x. dft_gas_swap_pair i x /\ inst_wf x) extra` by
    (simp[Abbr `missing`, Abbr `extra`, EVERY_MEM, MEM_FILTER] >> rpt strip_tac >>
     metis_tac[dftSsaPreserveTheory.id_before_append,
               dftScheduleOrderTheory.id_before_cons, dft_gas_swap_pair_sym, MEM]) >>
  irule stable_replay_suffix_observation >>
  goal_assum (drule_at (Pat `inv_ev_ftrace _ _ _ _ _ _ u`)) >>
  goal_assum (drule_at (Pat `inv_ev_ftrace _ _ _ _ _ _ v`)) >> simp[]
QED

Theorem historical_scheduled_observation[local]:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bt /\
  bb.bb_instructions = ps ++ (pre ++ i::post) /\
  bt.bb_instructions = ps ++ (scheduled ++ i::later) /\
  EVERY (\x. is_pseudo x.inst_opcode) ps /\
  EVERY (\x. ~is_pseudo x.inst_opcode) (pre ++ i::post) /\
  ALL_DISTINCT (pre ++ i::post) /\
  inv_ev_ftrace orc p d C pre s u /\
  inv_ev_ftrace orc p d C scheduled s v ==>
  (!op. MEM op i.inst_operands ==> eval_operand op u = eval_operand op v) /\
  u.vs_initial_fmp = v.vs_initial_fmp
Proof
  strip_tac >>
  `FILTER (\x. is_pseudo x.inst_opcode) bb.bb_instructions = ps /\
   FILTER (\x. ~is_pseudo x.inst_opcode) bb.bb_instructions = pre ++ i::post` by
    (`FILTER (\x. is_pseudo x.inst_opcode) ps = ps /\
      FILTER (\x. ~is_pseudo x.inst_opcode) ps = [] /\
      FILTER (\x. is_pseudo x.inst_opcode) (pre ++ i::post) = [] /\
      FILTER (\x. ~is_pseudo x.inst_opcode) (pre ++ i::post) = pre ++ i::post` by
       (simp[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM] >> fs[EVERY_MEM]) >>
     asm_rewrite_tac[FILTER_APPEND_DISTRIB, APPEND_NIL, APPEND]) >>
  drule_all dft_fn_rel_lookup_order >> strip_tac >>
  qpat_x_assum `dft_block_rel _ _` mp_tac >>
  simp[dft_block_rel_def] >> strip_tac >> gvs[] >>
  `EVERY (from_block bb.bb_instructions) scheduled /\
   EVERY (from_block bb.bb_instructions) later` by
    metis_tac[APPEND_ASSOC, APPEND] >>
  drule_all inv_ftrace_original_representatives >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d C consumed s v` >>
  qpat_assum `EVERY (from_block _) later`
    (mp_tac o MATCH_MP inv_from_block_representatives) >> strip_tac >>
  rename1 `MAP (\x. x.inst_id) later0 = MAP (\x. x.inst_id) later` >>
  `ALL_DISTINCT (MAP (\x. x.inst_id) bb.bb_instructions)` by
    metis_tac[dft_fn_rel_def, wf_fn_block_inst_ids_distinct] >>
  `PERM (consumed ++ i::later0) (pre ++ i::post)` by
    (irule inv_original_ids_perm >> conj_tac
     >- (qexists `bb.bb_instructions` >> fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
     asm_rewrite_tac[MAP_APPEND, MAP] >> metis_tac[APPEND_ASSOC, APPEND]) >>
  `MAP (\x. x.inst_id) bt.bb_instructions =
    MAP (\x. x.inst_id) ps ++ MAP (\x. x.inst_id) (consumed ++ i::later0)` by
    (asm_rewrite_tac[MAP_APPEND, MAP] >> metis_tac[APPEND_ASSOC, APPEND]) >>
  `!x y. id_before (pre ++ i::post) x y /\ id_before (consumed ++ i::later0) y x ==>
    dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y` by
    (rpt gen_tac >> strip_tac >>
     `MEM x bb.bb_instructions /\ MEM y bb.bb_instructions /\
      ~is_pseudo x.inst_opcode /\ ~is_pseudo y.inst_opcode` by
       (`MEM x (pre ++ i::post) /\ MEM y (pre ++ i::post)` by
          metis_tac[id_before_mem] >>
        fs[EVERY_MEM] >> metis_tac[]) >>
     `id_before (MAP (\x. x.inst_id) bb.bb_instructions) x.inst_id y.inst_id /\
      id_before (MAP (\x. x.inst_id) bt.bb_instructions) y.inst_id x.inst_id` by
       (`id_before (MAP (\x. x.inst_id) ps ++ MAP (\x. x.inst_id) (pre ++ i::post)) x.inst_id y.inst_id /\
         id_before (MAP (\x. x.inst_id) ps ++ MAP (\x. x.inst_id) (consumed ++ i::later0)) y.inst_id x.inst_id` by
          metis_tac[id_before_map, id_before_append_right] >>
        conj_tac
        >- (qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
            qpat_x_assum `id_before (MAP _ ps ++ MAP _ (pre ++ i::post)) _ _` mp_tac >>
            pure_rewrite_tac[GSYM APPEND_ASSOC, MAP_APPEND, MAP, APPEND] >> simp[]) >>
        qpat_assum `MAP _ bt.bb_instructions = _` SUBST1_TAC >>
        first_assum ACCEPT_TAC) >>
     drule_all inv_lookup_inversion_swap >> simp[]) >>
  irule historical_normalized_observation >>
  rpt (first_assum (irule_at Any)) >> simp[] >> metis_tac[]
QED

Theorem focus_historical_native_observation:
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  dft_fn_rel sf tf /\ MEM bb sf.fn_blocks /\
  lookup_block name sf.fn_blocks = SOME bb /\
  lookup_block name tf.fn_blocks = SOME bt /\
  bb.bb_instructions = ps ++ xs /\ bt.bb_instructions = ps ++ ys /\
  EVERY (\x. is_pseudo x.inst_opcode) ps /\ EVERY (\x. ~is_pseudo x.inst_opcode) xs /\
  ALL_DISTINCT xs /\ be.vs_inst_idx = LENGTH ps /\
  q < LENGTH xs /\ k < LENGTH ys /\ EL q xs = i /\ EL k ys = i /\
  EVERY (\x. ~is_terminator x.inst_opcode) (TAKE q xs) /\
  EVERY (\x. ~is_terminator x.inst_opcode) (TAKE k ys) /\
  FOLDR (dft_exec_cons source_fuel C7) OK (TAKE q xs)
    (be with vs_gas_readings := reads) = OK u /\
  FOLDR (dft_exec_cons target_fuel C8) OK (TAKE k ys) be = OK v /\
  trace_agrees orc (trace_block a e source_fuel C7 sf
    (bb with bb_instructions := TAKE (LENGTH ps + q) bb.bb_instructions)
    (be with vs_gas_readings := reads)) /\
  trace_agrees orc (trace_block a e target_fuel C8 tf
    (bt with bb_instructions := TAKE (LENGTH ps + k) bt.bb_instructions) be) ==>
  (!op. MEM op i.inst_operands ==> eval_operand op u = eval_operand op v) /\
  u.vs_initial_fmp = v.vs_initial_fmp
Proof
  strip_tac >>
  `inv_ev_prefix orc a e C7 bb q (be with vs_gas_readings := v.vs_gas_readings)
     (u with vs_gas_readings := v.vs_gas_readings)` by
    (mp_tac (Q.SPECL [`source_fuel`, `C7`, `sf`, `bb`,
       `be with vs_gas_readings := reads`, `u`, `a`, `e`, `q`,
       `orc`, `v.vs_gas_readings`] native_prefix_oracle) >>
     gvs[DROP_LENGTH_APPEND, AC ADD_ASSOC ADD_COMM]) >>
  `inv_ev_prefix orc a e C8 bt k (be with vs_gas_readings := v.vs_gas_readings) v` by
    (mp_tac (Q.SPECL [`target_fuel`, `C8`, `tf`, `bt`, `be`, `v`, `a`,
       `e`, `k`, `orc`, `v.vs_gas_readings`] native_prefix_oracle) >>
     gvs[DROP_LENGTH_APPEND, AC ADD_ASSOC ADD_COMM]) >>
  `inv_ev_prefix orc a e C7 bt k (be with vs_gas_readings := v.vs_gas_readings) v` by
    (drule inv_ev_prefix_context_reflect >>
     disch_then (drule_at (Pat `inv_ev_prefix _ _ _ C8 _ _ _ _`)) >> simp[]) >>
  qpat_assum `inv_ev_prefix _ _ _ C7 bb _ _ _` (mp_tac o MATCH_MP inv_ev_prefix_ftrace) >>
  qpat_assum `inv_ev_prefix _ _ _ C7 bt _ _ _` (mp_tac o MATCH_MP inv_ev_prefix_ftrace) >>
  simp[DROP_LENGTH_APPEND] >> ntac 2 disch_tac >>
  `TAKE q xs ++ i :: DROP (SUC q) xs = xs` by
    (qpat_assum `q < LENGTH xs` (mp_then Any mp_tac TAKE_DROP_SUC) >> simp[]) >>
  `TAKE k ys ++ i :: DROP (SUC k) ys = ys` by
    (qpat_assum `k < LENGTH ys` (mp_then Any mp_tac TAKE_DROP_SUC) >> simp[]) >>
  `(!op. MEM op i.inst_operands ==>
    eval_operand op (u with vs_gas_readings := v.vs_gas_readings) = eval_operand op v) /\
    (u with vs_gas_readings := v.vs_gas_readings).vs_initial_fmp = v.vs_initial_fmp` by
    (irule historical_scheduled_observation >>
     goal_assum (drule_at (Pat `inv_ev_ftrace _ _ _ _ _ _ (u with vs_gas_readings := _)`)) >>
     goal_assum (drule_at (Pat `inv_ev_ftrace _ _ _ _ _ _ v`)) >>
     goal_assum (drule_at (Pat `dft_fn_rel _ _`)) >>
     goal_assum (drule_at (Pat `MEM _ sf.fn_blocks`)) >>
     goal_assum (drule_at (Pat `lookup_block _ tf.fn_blocks = _`)) >>
     goal_assum (drule_at (Pat `lookup_block _ sf.fn_blocks = _`)) >>
     qexistsl [`DROP (SUC k) ys`, `DROP (SUC q) xs`, `ps`] >>
     asm_rewrite_tac[]) >>
  fs[gasOracleReplayTheory.gas_eval_operand]
QED
