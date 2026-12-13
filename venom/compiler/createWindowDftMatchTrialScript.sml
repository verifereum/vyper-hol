Theory createWindowDftMatchTrial
Ancestors
  createWindowDftOrderTrial createWindowDftTrial dftScheduleOrder dftWf
  dftRunRel dftAvailability
  venomInst venomEffects venomWf venomWfProps venomState venomExecSemantics
  list rich_list pred_set finite_map sorting

Definition window_skipped_fields_def:
  window_skipped_fields skipped tv tr tw <=>
    tv = BIGUNION (set (MAP (\i. set i.inst_outputs) skipped)) /\
    tr = BIGUNION (set (MAP (\i. read_effects i.inst_opcode) skipped)) /\
    tw = BIGUNION (set (MAP (\i. window_write_effects i.inst_opcode) skipped))
End

Theorem window_skipped_fields_cons:
  window_skipped_fields skipped tv tr tw ==>
  window_skipped_fields (x::skipped)
    (tv UNION set x.inst_outputs) (tr UNION read_effects x.inst_opcode)
    (tw UNION window_write_effects x.inst_opcode)
Proof
  simp[window_skipped_fields_def, UNION_COMM]
QED

Theorem window_skipped_fields_step:
  window_skipped_fields skipped tv tr tw /\
  (!i. MEM i skipped ==> DISJOINT (set i.inst_outputs) (set x.inst_outputs)) ==>
  window_skipped_fields skipped (tv DIFF set x.inst_outputs) tr tw
Proof
  simp[window_skipped_fields_def, EXTENSION, IN_BIGUNION, MEM_MAP,
       DISJOINT_DEF] >> metis_tac[]
QED

Theorem window_dependent_has_predecessor:
  window_skipped_fields skipped tv tr tw ==>
  (window_dependent tv tr tw x <=>
   ?i. MEM i skipped /\
       window_dependent (set i.inst_outputs) (read_effects i.inst_opcode)
         (window_write_effects i.inst_opcode) x)
Proof
  simp[window_skipped_fields_def, window_dependent_def, DISJOINT_DEF,
       EXTENSION, IN_BIGUNION, MEM_MAP] >> metis_tac[]
QED

(* For any schedule preserving single-pair data and effect conflicts,
   each skipped instruction and the instruction that closes the window
   stay on the create's side of the cut. *)
Theorem window_dependent_stays_at_or_after_create:
  window_skipped_fields skipped tv tr tw /\ window_dependent tv tr tw x /\
  ALL_DISTINCT ids /\
  (!i. MEM i skipped ==>
       i.inst_id = c.inst_id \/ id_before ids c.inst_id i.inst_id) /\
  (!i. MEM i skipped /\
       window_dependent (set i.inst_outputs) (read_effects i.inst_opcode)
         (window_write_effects i.inst_opcode) x ==>
       id_before ids i.inst_id x.inst_id) ==>
  id_before ids c.inst_id x.inst_id
Proof
  strip_tac >>
  drule_then (qspec_then `x` mp_tac) window_dependent_has_predecessor >>
  simp[] >> strip_tac >> metis_tac[id_before_trans]
QED

Theorem window_closing_root_excludes_later_hoist:
  ALL_DISTINCT ids /\
  id_before ids c.inst_id a.inst_id /\
  id_before ids a.inst_id x.inst_id ==>
  ~id_before ids x.inst_id c.inst_id
Proof
  metis_tac[id_before_trans, id_before_distinct_endpoints]
QED

Triviality trial_window_order_distinct:
  bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  np_defs_before_uses bb.bb_instructions ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) (trial_dft_body order bb.bb_instructions))
Proof
  strip_tac >> drule_all trial_dft_body_valid >>
  disch_then (qspec_then `order` strip_assume_tac) >>
  metis_tac[dftCorrectnessTheory.all_distinct_map_filter, ALL_DISTINCT_PERM, PERM_SYM]
QED

Theorem trial_window_dependent_order:
  bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
  np_defs_before_uses bb.bb_instructions /\
  bb.bb_instructions = pre ++ [a] ++ post /\ ~is_pseudo a.inst_opcode /\
  ids = MAP (\i. i.inst_id) (trial_dft_body order bb.bb_instructions) /\
  window_skipped_fields skipped tv tr tw /\
  (!i. MEM i skipped ==> MEM i pre /\ ~is_pseudo i.inst_opcode /\
       (i.inst_id = c.inst_id \/ id_before ids c.inst_id i.inst_id)) /\
  window_dependent tv tr tw a ==>
  id_before ids c.inst_id a.inst_id
Proof
  strip_tac >>
  `ALL_DISTINCT ids` by metis_tac[trial_window_order_distinct] >>
  irule window_dependent_stays_at_or_after_create >> simp[] >>
  qexistsl [`skipped`, `tr`, `tv`, `tw`] >> simp[] >>
  reverse conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `MEM i pre /\ ~is_pseudo i.inst_opcode` by metis_tac[] >>
  `MEM i bb.bb_instructions /\ MEM a bb.bb_instructions` by simp[] >>
  `id_before (MAP (\i. i.inst_id) bb.bb_instructions) i.inst_id a.inst_id` by
    (`?k. k < LENGTH pre /\ EL k pre = i` by metis_tac[MEM_EL] >>
     simp[id_before_def, EL_MAP] >> qexistsl [`k`, `LENGTH pre`] >>
     simp[EL_MAP, EL_APPEND_EQN]) >>
  qpat_assum `bb.bb_instructions = pre ++ [a] ++ post`
    (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  drule_all trial_dft_body_window_dep_order >> simp[]
QED

Triviality distinct_outputs_of_distinct_insts:
  !bi.
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bi)) /\
    x <> y /\ MEM x bi /\ MEM y bi ==>
    DISJOINT (set x.inst_outputs) (set y.inst_outputs)
Proof
  gen_tac >> simp[DISJOINT_DEF, EXTENSION] >> strip_tac >> gen_tac >>
  rename1 `~MEM v x.inst_outputs \/ ~MEM v y.inst_outputs` >>
  Cases_on `MEM v x.inst_outputs` >> simp[] >> strip_tac >>
  qspecl_then [`bi`, `x`, `v`] mp_tac producing_inst_distinct_outputs >>
  qspecl_then [`bi`, `y`, `v`] mp_tac producing_inst_distinct_outputs >> simp[]
QED

Definition trial_window_assertions_ok_def:
  trial_window_assertions_ok fn PG s G0 tn0 bb k <=>
    !tv tr tw G tn w x.
      create_window (\G tn fn w. T) fn PG s G0 tn0 tv tr tw G tn w /\
      w.vs_current_bb = s.vs_current_bb /\
      s.vs_inst_idx < w.vs_inst_idx /\ w.vs_inst_idx < k /\
      get_instruction bb w.vs_inst_idx = SOME x /\
      MEM x.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
      ~window_dependent tv tr tw x ==>
      ?w'. step_inst_base x w = OK w'
End

Definition trial_window_before_def:
  trial_window_before fn PG s G0 tn0 bb k x <=>
    ?tv tr tw G tn w.
      create_window (\G tn fn w. T) fn PG s G0 tn0 tv tr tw G tn w /\
      w.vs_current_bb = s.vs_current_bb /\ w.vs_inst_idx = k /\
      get_instruction bb k = SOME x /\ ~window_dependent tv tr tw x
End

Theorem trial_window_assertion_free:
  bb.bb_instructions = pre ++ [c] ++ mid ++ post /\
  s.vs_inst_idx = LENGTH pre /\
  EVERY (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) mid ==>
  trial_window_assertions_ok fn PG s G0 tn0 bb (LENGTH pre + 1 + LENGTH mid)
Proof
  simp[trial_window_assertions_ok_def, get_instruction_def, EVERY_EL] >>
  rpt strip_tac >>
  `w.vs_inst_idx - (LENGTH pre + 1) < LENGTH mid` by decide_tac >>
  `EL w.vs_inst_idx (pre ++ [c] ++ mid ++ post) =
    EL (w.vs_inst_idx - (LENGTH pre + 1)) mid` by
    (`~(w.vs_inst_idx < LENGTH pre) /\
       ~(w.vs_inst_idx - LENGTH pre < 1) /\
       w.vs_inst_idx - LENGTH pre - 1 = w.vs_inst_idx - (LENGTH pre + 1)` by
        decide_tac >>
     simp[EL_APPEND_EQN]) >>
  qpat_x_assum `!n. n < LENGTH mid ==> _`
    (qspec_then `w.vs_inst_idx - (LENGTH pre + 1)` mp_tac) >> gvs[]
QED

Triviality trial_window_index:
  bb.bb_instructions = pre ++ x::post ==>
  get_instruction bb (LENGTH pre) = SOME x
Proof
  simp[get_instruction_def, EL_APPEND_EQN]
QED

Triviality window_phi_frame:
  !insts s t.
    window_eval_phis tv prev s insts = OK t ==>
    t.vs_memory = s.vs_memory /\ t.vs_initial_fmp = s.vs_initial_fmp
Proof
  Induct >> simp[window_eval_phis_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> fs[] >>
  Cases_on `window_phi_dependent tv prev h` >> fs[] >>
  Cases_on `eval_one_phi s h` >> gvs[] >>
  rename1 `eval_one_phi s h = SOME pair` >> PairCases_on `pair` >> gvs[] >>
  Cases_on `window_eval_phis tv prev s insts` >> gvs[update_var_def] >>
  metis_tac[]
QED

Triviality window_independent_preserves_memory:
  {Eff_MEMORY; Eff_BALANCE} SUBSET tr /\ ~window_dependent tv tr tw x /\
  ~is_terminator x.inst_opcode /\ step_inst_base x w = OK w' ==>
  w'.vs_memory = w.vs_memory
Proof
  strip_tac >>
  `Eff_MEMORY NOTIN window_write_effects x.inst_opcode /\
   Eff_BALANCE NOTIN window_write_effects x.inst_opcode` by
    (fs[window_dependent_def, SUBSET_DEF, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  `~MEM x.inst_opcode [CREATE; CREATE2]` by
    (strip_tac >> gvs[window_write_effects_def, all_effects_def]) >>
  `Eff_MEMORY NOTIN write_effects x.inst_opcode` by fs[window_write_effects_def] >>
  Cases_on `is_alloca_op x.inst_opcode`
  >- (`x.inst_opcode = ALLOCA` by
        (Cases_on `x.inst_opcode` >> fs[is_alloca_op_def]) >>
      `step_inst 0 C x w = OK w'` by fs[step_inst_non_invoke] >>
      `x.inst_opcode <> INVOKE` by simp[] >>
      drule_all venomMemPropsTheory.step_inst_alloca_preserves_memory >> simp[]) >>
  metis_tac[venomInstProofs3Theory.step_inst_base_preserves_memory]
QED

Theorem create_window_preserves_memory_fmp:
  !cont fn PG s G0 tn0 tv tr tw G tn w.
    create_window cont fn PG s G0 tn0 tv tr tw G tn w ==>
    all_effects SUBSET tr /\
    w.vs_memory = s.vs_memory /\ w.vs_initial_fmp = s.vs_initial_fmp
Proof
  ho_match_mp_tac create_window_ind >> rpt conj_tac >> rpt strip_tac >>
  simp[jump_to_def, read_effects_def] >>
  fs[read_effects_def] >>
  all_tac
  >>~- ([`all_effects SUBSET _ UNION _`], fs[SUBSET_DEF] >> metis_tac[])
  >- (`{Eff_MEMORY; Eff_BALANCE} SUBSET tr` by
        fs[SUBSET_DEF, all_effects_def] >>
      drule_all window_independent_preserves_memory >> simp[])
  >- (drule ctxLookupAgreeHelpersTheory.step_inst_base_initial_fmp >> simp[])
  >- (drule window_phi_frame >> simp[jump_to_def])
  >- (drule window_phi_frame >> simp[jump_to_def])
QED

Theorem create_window_scheduled_initial_fmp:
  inv_ev_ftrace orc p d C pre start s /\
  inv_ev_ftrace orc p d C scheduled start t /\
  create_window cont fn PG (s with vs_gas_readings := rs) G0 tn0 tv tr tw G tn w ==>
  w.vs_initial_fmp = t.vs_initial_fmp
Proof
  strip_tac >>
  drule create_window_preserves_memory_fmp >> simp[] >>
  metis_tac[dftGasInvExtractionTheory.inv_ev_ftrace_initial_fmp]
QED

Theorem trial_crossing_memory_writer_order:
  bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  np_defs_before_uses bb.bb_instructions /\
  MEM c bb.bb_instructions /\ MEM x bb.bb_instructions /\ MEM z bb.bb_instructions /\
  MEM c.inst_opcode [CREATE; CREATE2] /\
  ~is_pseudo x.inst_opcode /\ ~is_pseudo z.inst_opcode /\
  Eff_MEMORY IN read_effects x.inst_opcode /\
  Eff_MEMORY IN window_write_effects z.inst_opcode /\
  orig = MAP (\i. i.inst_id) bb.bb_instructions /\
  ids = MAP (\i. i.inst_id) (trial_dft_body order bb.bb_instructions) /\
  id_before orig c.inst_id x.inst_id /\ id_before ids x.inst_id c.inst_id ==>
  (id_before orig z.inst_id c.inst_id ==> id_before ids z.inst_id x.inst_id) /\
  (id_before orig c.inst_id z.inst_id ==> id_before ids x.inst_id z.inst_id)
Proof
  strip_tac >>
  `~is_pseudo c.inst_opcode` by gvs[is_pseudo_def] >>
  `~trial_effects_independent z.inst_opcode x.inst_opcode /\
   ~trial_effects_independent c.inst_opcode z.inst_opcode` by
    (simp[trial_effects_independent_def, DISJOINT_DEF, EXTENSION] >>
     fs[read_effects_def, all_effects_def] >> metis_tac[]) >>
  conj_tac >> strip_tac
  >- (`id_before orig z.inst_id x.inst_id` by metis_tac[id_before_trans] >>
      gvs[] >> irule trial_dft_body_effect_order >> simp[]) >>
  `id_before ids c.inst_id z.inst_id` by
    (gvs[] >> irule trial_dft_body_effect_order >> simp[]) >>
  irule id_before_trans >> conj_tac
  >- (gvs[] >> irule trial_window_order_distinct >> simp[]) >>
  qexists_tac `c.inst_id` >> simp[]
QED

Theorem trial_window_operands_defined:
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  dft_remaining_inv fn bb (skipped ++ x::post) w /\
  window_skipped_fields skipped tv tr tw /\ ~window_dependent tv tr tw x /\
  ~is_terminator x.inst_opcode /\ ~MEM x.inst_opcode [INVOKE; CODECOPY] ==>
  !op. MEM op x.inst_operands ==> ?v. eval_operand op w = SOME v
Proof
  strip_tac >>
  mp_tac (Q.INST [`ops` |-> `x.inst_operands`, `s` |-> `w`]
    dft_swap_operand_defined) >> impl_tac >- (
  drule_all dft_remaining_inv_head_order >> strip_tac >>
  fs[dft_remaining_inv_def] >> conj_tac
  >- (mp_tac (Q.INST [`inst` |-> `x`, `s` |-> `w`, `fn` |-> `fn`, `bb` |-> `bb`]
        dft_ready_operand_defined) >>
      `x.inst_opcode <> PHI` by (strip_tac >> gvs[is_pseudo_def]) >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
        metis_tac[wf_fn_block_inst_ids_distinct] >>
      simp[] >> impl_tac >- (rpt strip_tac >>
      Cases_on `MEM d skipped`
      >- (`v IN tv` by
            (fs[window_skipped_fields_def, IN_BIGUNION, MEM_MAP] >> metis_tac[]) >>
          fs[window_dependent_def, inst_uses_def, MEM_operand_vars_eq_Var,
             DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
      `d <> x /\ ~MEM d post` by
        metis_tac[id_before_asym, id_before_distinct_endpoints] >>
      qpat_x_assum `!d v. _` irule >> qexists_tac `d` >> simp[]) >>
      simp[]) >>
  metis_tac[]) >> simp[]
QED

Theorem trial_window_step_without_assert:
  inst_wf x /\ ~is_pseudo x.inst_opcode /\ ~is_terminator x.inst_opcode /\
  ~MEM x.inst_opcode [ALLOCA; ASSERT; ASSERT_UNREACHABLE] /\
  all_effects SUBSET tr /\ ~window_dependent tv tr tw x /\
  (!op. MEM op x.inst_operands ==> ?v. eval_operand op w = SOME v) ==>
  ?w'. step_inst_base x w = OK w'
Proof
  strip_tac >>
  `opcode_fail_class x.inst_opcode = NoFail /\
   ~dft_swap_runtime_error_opcode x.inst_opcode /\ x.inst_opcode <> INVOKE` by
    (`!opc. ~is_terminator opc /\ ~MEM opc [ASSERT; ASSERT_UNREACHABLE] /\
         (opcode_fail_class opc <> NoFail \/ dft_swap_runtime_error_opcode opc \/
          opc = INVOKE) ==>
         ?eff. eff IN all_effects /\ eff IN window_write_effects opc` by
       (Cases >> simp[opcode_fail_class_def, is_terminator_def,
          dft_swap_runtime_error_opcode_def, window_write_effects_def,
          write_effects_def, all_effects_def] >> metis_tac[]) >>
     qpat_x_assum `~window_dependent _ _ _ _` mp_tac >>
     simp[window_dependent_def, SUBSET_DEF, DISJOINT_DEF, EXTENSION] >>
     fs[SUBSET_DEF] >> metis_tac[]) >>
  mp_tac (Q.INST [`inst` |-> `x`, `s` |-> `w`, `fuel` |-> `0`]
    dft_swap_guarded_nofail_total) >>
  fs[step_inst_non_invoke]
QED

Triviality trial_window_remaining_idx[simp]:
  dft_remaining_inv fn bb todo (w with vs_inst_idx := k) <=>
  dft_remaining_inv fn bb todo w
Proof
  simp[dft_remaining_inv_def]
QED

Triviality trial_window_prefix_walk:
  !mid pre tv tr tw G tn w skipped.
    bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
    np_defs_before_uses bb.bb_instructions /\
    wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
    EVERY inst_wf bb.bb_instructions /\
    bb.bb_instructions = pre ++ mid ++ x::post /\
    EVERY (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode /\
      i.inst_opcode <> ALLOCA) (mid ++ [x]) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    ids = MAP (\i. i.inst_id) (trial_dft_body order bb.bb_instructions) /\
    id_before ids x.inst_id c.inst_id /\
    trial_window_assertions_ok fn PG s G0 tn0 bb (LENGTH pre + LENGTH mid) /\
    create_window (\G tn fn w. T) fn PG s G0 tn0 tv tr tw G tn w /\
    w.vs_current_bb = s.vs_current_bb /\ w.vs_inst_idx = LENGTH pre /\
    s.vs_inst_idx < LENGTH pre /\
    window_skipped_fields skipped tv tr tw /\
    dft_remaining_inv fn bb (REVERSE skipped ++ mid ++ x::post) w /\
    (!i. MEM i skipped ==> MEM i pre /\ ~is_pseudo i.inst_opcode /\
       (i.inst_id = c.inst_id \/ id_before ids c.inst_id i.inst_id)) ==>
    trial_window_before fn PG s G0 tn0 bb (LENGTH pre + LENGTH mid) x
Proof
  Induct
  >- (simp[] >> rpt strip_tac >>
      `get_instruction bb (LENGTH pre) = SOME x` by simp[get_instruction_def, EL_APPEND_EQN] >>
      `ALL_DISTINCT ids` by metis_tac[trial_window_order_distinct] >>
      `~window_dependent tv tr tw x` by
        (strip_tac >> drule_all trial_window_dependent_order >>
         metis_tac[id_before_trans, id_before_distinct_endpoints]) >>
      rw[trial_window_before_def] >>
      qexistsl [`tv`, `tr`, `tw`, `G`, `tn`, `w`] >> simp[]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `lookup_block w.vs_current_bb fn.fn_blocks = SOME bb` by simp[] >>
  `get_instruction bb w.vs_inst_idx = SOME h` by
    (simp[] >> irule trial_window_index >> qexists_tac `mid ++ x::post` >> fs[]) >>
  Cases_on `window_dependent tv tr tw h`
  >- suspend "skip" >>
  suspend "step"
QED

Resume trial_window_prefix_walk[skip]:
  `bb.bb_instructions = pre ++ [h] ++ (mid ++ [x] ++ post)` by simp[APPEND_ASSOC] >>
  `id_before ids c.inst_id h.inst_id` by
    (drule_all trial_window_dependent_order >> simp[]) >>
  qabbrev_tac `can_skip = (h.inst_outputs <> [] \/ read_effects h.inst_opcode <> empty_effects \/
   window_write_effects h.inst_opcode <> empty_effects)` >>
  `can_skip` by
    (simp_tac pure_ss [Abbr `can_skip`] >> CCONTR_TAC >>
     qpat_x_assum `~(_ \/ _ \/ _)` (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM, NOT_CLAUSES]) >>
     `id_before (MAP (\i. i.inst_id) bb.bb_instructions) h.inst_id x.inst_id` by
       (simp[id_before_def, EL_MAP] >> qexistsl [`LENGTH pre`, `LENGTH pre + SUC (LENGTH mid)`] >>
        simp[EL_MAP, EL_APPEND_EQN, arithmeticTheory.ADD1]) >>
     `MEM h bb.bb_instructions /\ MEM x bb.bb_instructions` by simp[] >>
     `id_before ids h.inst_id x.inst_id` by
       (drule_all trial_dft_body_root_order >> simp[]) >>
     `ALL_DISTINCT ids` by metis_tac[trial_window_order_distinct] >>
     metis_tac[window_closing_root_excludes_later_hoist]) >>
  `create_window (\G tn fn w. T) fn PG s G0 tn0
     (tv UNION set h.inst_outputs) (tr UNION read_effects h.inst_opcode)
     (tw UNION window_write_effects h.inst_opcode)
     (DRESTRICT G (COMPL (set h.inst_outputs)))
     (tn with t_var := DRESTRICT tn.t_var (COMPL (set h.inst_outputs)))
     (w with vs_inst_idx := SUC w.vs_inst_idx)` by
    (irule (cj 2 create_window_rules) >> fs[Abbr `can_skip`] >> metis_tac[]) >>
  `LENGTH (pre ++ [h]) + LENGTH mid = LENGTH pre + SUC (LENGTH mid)` by
    (simp[] >> decide_tac) >>
  first_x_assum (qspecl_then
    [`pre ++ [h]`, `tv UNION set h.inst_outputs`, `tr UNION read_effects h.inst_opcode`,
     `tw UNION window_write_effects h.inst_opcode`,
     `DRESTRICT G (COMPL (set h.inst_outputs))`,
     `tn with t_var := DRESTRICT tn.t_var (COMPL (set h.inst_outputs))`,
     `w with vs_inst_idx := SUC w.vs_inst_idx`, `h::skipped`] mp_tac) >>
  qpat_x_assum `LENGTH (pre ++ [h]) + LENGTH mid = _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp[APPEND_ASSOC, arithmeticTheory.ADD1] >> impl_tac
  >- (`dft_remaining_inv fn bb (REVERSE skipped ++ [h] ++ mid ++ x::post) w` by
        (qpat_assum `dft_remaining_inv _ _ _ w` mp_tac >>
         simp_tac pure_ss [GSYM APPEND_ASSOC, APPEND] >>
         simp[]) >>
      `s.vs_inst_idx < LENGTH pre + 1` by decide_tac >>
      simp[window_skipped_fields_cons] >> gvs[] >> metis_tac[]) >>
  simp[]
QED

Resume trial_window_prefix_walk[step]:
  `dft_remaining_inv fn bb (REVERSE skipped ++ h::(mid ++ x::post)) w` by
    (`h::(mid ++ x::post) = (h::mid) ++ x::post` by simp[] >>
     pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[]) >>
  `?w'. step_inst_base h w = OK w'` by
    (Cases_on `MEM h.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
     >- (fs[trial_window_assertions_ok_def] >>
         first_x_assum irule >> simp[] >>
         qexistsl [`G`, `tn`, `tr`, `tv`, `tw`] >> simp[]) >>
     `all_effects SUBSET tr` by metis_tac[create_window_preserves_memory_fmp] >>
     `~MEM h.inst_opcode [INVOKE; CODECOPY]` by
       (CCONTR_TAC >> fs[] >>
        `Eff_MEMORY IN tr /\ Eff_MEMORY IN window_write_effects h.inst_opcode` by
          fs[SUBSET_DEF, all_effects_def, window_write_effects_def, write_effects_def] >>
        fs[window_dependent_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
     `inst_wf h` by (fs[EVERY_MEM] >> metis_tac[]) >>
     mp_tac (Q.INST [`x` |-> `h`] trial_window_step_without_assert) >>
     simp[] >> disch_then irule >>
     mp_tac (Q.INST [`x` |-> `h`, `skipped` |-> `REVERSE skipped`,
       `post` |-> `mid ++ x::post`] trial_window_operands_defined) >>
     fs[MAP_REVERSE, window_skipped_fields_def]) >>
  `dft_remaining_inv fn bb (REVERSE skipped ++ mid ++ x::post)
    (w' with vs_inst_idx := SUC w.vs_inst_idx)` by
    (`step_inst 0 C h w = OK w'` by
       metis_tac[step_inst_non_invoke, venomExecProofsTheory.step_inst_base_OK_not_INVOKE] >>
     mp_tac (Q.INST [`y` |-> `h`, `pre` |-> `REVERSE skipped`,
       `post` |-> `mid ++ x::post`, `t` |-> `w'`, `s` |-> `w`,
       `fuel` |-> `0`] dft_remaining_inv_step) >>
     simp[APPEND_ASSOC]) >>
  `w'.vs_current_bb = w.vs_current_bb` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow,
              venomExecProofsTheory.step_inst_base_OK_not_INVOKE,
              step_inst_non_invoke] >>
  `create_window (\G tn fn w. T) fn PG s G0 tn0 (tv DIFF set h.inst_outputs) tr tw
     (step_prov PG G h w') (step_taint h w w' tn)
     (w' with vs_inst_idx := SUC w.vs_inst_idx)` by
    (irule (cj 3 create_window_rules) >> metis_tac[]) >>
  `window_skipped_fields skipped (tv DIFF set h.inst_outputs) tr tw` by
    (irule window_skipped_fields_step >> simp[] >> rpt strip_tac >>
     `MEM i pre` by metis_tac[] >>
     `i <> h` by (strip_tac >> gvs[ALL_DISTINCT_APPEND, MEM_MAP] >> metis_tac[]) >>
     irule distinct_outputs_of_distinct_insts >> simp[] >>
     qexists_tac `bb.bb_instructions` >> simp[]) >>
  `LENGTH (pre ++ [h]) + LENGTH mid = LENGTH pre + SUC (LENGTH mid)` by
    (simp[] >> decide_tac) >>
  first_x_assum (qspecl_then
    [`pre ++ [h]`, `tv DIFF set h.inst_outputs`, `tr`, `tw`,
     `step_prov PG G h w'`, `step_taint h w w' tn`,
     `w' with vs_inst_idx := SUC w.vs_inst_idx`, `skipped`] mp_tac) >>
  qpat_x_assum `LENGTH (pre ++ [h]) + LENGTH mid = _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  `s.vs_inst_idx < LENGTH pre + 1` by decide_tac >>
  simp[APPEND_ASSOC, arithmeticTheory.ADD1]
QED

Finalise trial_window_prefix_walk[local]

Theorem trial_hoisted_read_window_steps:
  bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
  np_defs_before_uses bb.bb_instructions /\
  wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  EVERY inst_wf bb.bb_instructions /\
  bb.bb_instructions = (pre ++ [c]) ++ mid ++ x::post /\
  EVERY (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode /\
    i.inst_opcode <> ALLOCA) (mid ++ [x]) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ s.vs_inst_idx = LENGTH pre /\
  MEM c.inst_opcode [CREATE; CREATE2] /\
  dft_remaining_inv fn bb (c::(mid ++ x::post)) s /\
  id_before (MAP (\i. i.inst_id) (trial_dft_body order bb.bb_instructions)) x.inst_id c.inst_id /\
  trial_window_assertions_ok fn PG s G0 tn0 bb (LENGTH pre + 1 + LENGTH mid) ==>
  trial_window_before fn PG s G0 tn0 bb (LENGTH pre + 1 + LENGTH mid) x
Proof
  strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME c` by
    (simp[] >> irule trial_window_index >> qexists_tac `mid ++ x::post` >> simp[]) >>
  `~is_pseudo c.inst_opcode` by fs[is_pseudo_def] >>
  drule_all (cj 1 create_window_rules) >> disch_then (qspecl_then
    [`\G tn fn w. T`, `PG`, `G0`, `tn0`] assume_tac) >>
  mp_tac (Q.SPECL [`mid`, `pre ++ [c]`, `set c.inst_outputs`, `read_effects c.inst_opcode`,
    `window_write_effects c.inst_opcode`, `DRESTRICT G0 (COMPL (set c.inst_outputs))`,
    `tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set c.inst_outputs))`,
    `s with vs_inst_idx := SUC s.vs_inst_idx`, `[c]`]
    (Q.INST [`ids` |-> `MAP (\i. i.inst_id) (trial_dft_body order bb.bb_instructions)`]
      trial_window_prefix_walk)) >>
  simp[APPEND_ASSOC, window_skipped_fields_def] >>
  `LENGTH mid + (LENGTH pre + 1) = LENGTH pre + 1 + LENGTH mid` by decide_tac >>
  metis_tac[]
QED
